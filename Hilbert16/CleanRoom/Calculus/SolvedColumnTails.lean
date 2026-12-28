import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.EnteringSymbolPayments
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.PaidBounds
import Hilbert16.CleanRoom.Calculus.PlainFamily
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RestrictionBoundsBack
import Hilbert16.CleanRoom.Calculus.SolvedTransition
import Hilbert16.CleanRoom.Calculus.SymbolReads
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.SharedTailBounds
import Hilbert16.IndependentDerivatives.SourceControls.SymbolTransport
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.OrdinaryPacketPackages.Restriction.Evaluation
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The owning tails of the old safe reply

An owning symbol reads the context occurrence on the very same
safe column as the ordinary old raws. Its paid tail labels and
derivative words replace the size estimate of the marked raw,
with the defect retained from the original sheet.
Source: `03-separation.tex:149–205,1380–1392`;
`04-calculus.tex:101–127,245–313,356–402`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives Hilbert16.CleanRoom.ScaleLoss
open Hilbert16.OrdinaryPacketPackages (ProductRoom)
open Hilbert16.RetestCompatibility.DerivativePassive (retainedSymbols retainedSymbols_sources)

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {p : Fin m} {slot : ComplexDerivativeSlot (n + k)}
  {T : OwningDerivativeSymbol C p slot} {W R Q : PacketRequest m n k b}
  {ι : Type} {A : ControlledPacketTests F b W ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} {B : DifferentiatedPacketBounds A E}

/-- The owning symbol's relative factor and the input source precision
give the raw defect rate at the square of their product. The factor
bound serves the same word class on the longer backward interval.
Source: `03-separation.tex:91–112,174–205,1380–1392`; `04-calculus.tex:46–77,356–432`. -/
theorem symbol_reads_at_sourceFloor (stable : SymbolBackstepStable T)
    {theta : PacketRequest m n k b → ℝ} (sources : OwningSymbolFactorTransport T theta)
    (hR : TailRequest p R) (hQ : TailRequest p Q) (extension : Q.GrowthExtension R)
    (guarded : TailUsesGuarded R) (pays : (T.demand R hR).Refines W)
    (common : CommonFar A A.threshold) {K K₀ : ℝ}
    (grow : PacketLabelGrowth A E (T.demand R hR) K) (grow₀ : PacketLabelGrowth A E (T.demand Q hQ) K₀)
    (side : T.sideNeed R K ≤ R.minimumSideWeight)
    {factor floor : ℝ} (factorPositive : 0 < factor)
    (factorBound : ∀ R', R.SameBeforeCeiling R' → factor ≤ theta R')
    (floorPositive : 0 < floor) (paid : floor ≤ B.sourcePrecision)
    {d : ℕ} (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ d → w ∈ Q.derivatives) :
    ∃ (H : RateThreshold m) (K' : ℝ), CommonFar A H ∧ 0 ≤ K' ∧
      RawsPaid A (fun i => (E i).lift) T.atlas Q.labels d H (T.growth Q K₀) K'
        ((factor * floor) * (factor * floor)) ∧
      StepsPaid A (fun i => (E i).lift) (fun i => nextLift (E i)) (fun sign j => C.logarithm sign j j)
        T.atlas false R.transitions d H K' := by
  obtain ⟨H, K', _, commonH, K'0, _, floorLe, raws, steps⟩ :=
    symbol_reads_withSourceBound T stable hR hQ extension guarded pays common B grow grow₀ side
      (mul_nonneg factorPositive.le floorPositive.le)
      (fun R' same tail guard refines growth need => by
        obtain ⟨X, bound⟩ := sources R' tail guard W refines ι A E B K growth need
        exact ⟨X, (mul_le_mul (factorBound R' same) paid floorPositive.le bound.factor_nonnegative).trans
          bound.common_precision⟩) words
  exact ⟨H, K', commonH, K'0, raws.mono subset_rfl le_rfl (fun _ _ h => h) le_rfl K'0 le_rfl floorLe, steps⟩

/-- Read the original symbol from the bounds of its restricted context.
The factor is bounded on the entire class of the representative request,
so the raw defect rate uses the same floor on the selected trial.
Source: `03-separation.tex:91–112,174–205,1380–1392`; `04-calculus.tex:46–77,356–432`. -/
theorem symbol_paid_at_sourceFloor_of_restricted (D : ProductRoom C) {K : PacketCore Tag F n b}
    (core : K = D.core) (common : CommonFar A A.threshold)
    {E₀ : ∀ i, PacketEvaluation K (A.test i)} (B₀ : DifferentiatedPacketBounds A E₀)
    {mark : ι → Bool → Fin m → Tag} (lifts : ∀ i, (E₀ i).lift = mark i)
    {G : PacketRequest m n k b → ℝ} (growth : ∀ X, X.Refines W → PacketLabelGrowth A E₀ X (G X))
    (stable : SymbolBackstepStable T)
    {theta : PacketRequest m n k b → ℝ} (sources : OwningSymbolFactorTransport T theta)
    {model : PacketRequest m n k b} (sameClass : model.SameBeforeCeiling R)
    {factor floor : ℝ} (factorPositive : 0 < factor)
    (factorBound : ∀ X, model.SameBeforeCeiling X → factor ≤ theta X)
    (floorPositive : 0 < floor) (paid : floor ≤ B₀.sourcePrecision)
    (hR : TailRequest p R) (hQ : TailRequest p Q) (extension : Q.GrowthExtension R)
    (guarded : TailUsesGuarded R) (pays : (T.demand R hR).Refines W) (pays₀ : (T.demand Q hQ).Refines W)
    (side : T.sideNeed R (G (T.demand R hR)) ≤ R.minimumSideWeight)
    {d : ℕ} (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ d → w ∈ Q.derivatives) :
    ∃ (H : RateThreshold m) (K' : ℝ) (next : ι → Bool → Fin m → Tag), CommonFar A H ∧ 0 ≤ K' ∧
      (∀ i sign (j : Fin m) (h : j.val + 1 < m), next i sign j = mark i sign ⟨j.val + 1, h⟩) ∧
      RawsPaid A mark T.atlas Q.labels d H (T.growth Q (G (T.demand Q hQ))) K'
        ((factor * floor) * (factor * floor)) ∧
      StepsPaid A mark next (fun sign j => C.logarithm sign j j) T.atlas false R.transitions d H K' := by
  subst core
  obtain ⟨H, K', commonH, K'0, raws, steps⟩ := symbol_reads_at_sourceFloor stable sources hR hQ extension guarded pays
    common (D.ofLabelGrowth (growth _ pays)) (D.ofLabelGrowth (growth _ pays₀)) side factorPositive
    (fun X same => factorBound X (sameClass.trans same)) floorPositive
    (B := D.ofDifferentiatedBounds B₀) paid words
  have marks : (fun i => (D.ofEval (E₀ i)).lift) = mark := funext lifts
  rw [marks] at raws steps
  refine ⟨H, K', fun i => nextLift (D.ofEval (E₀ i)), commonH, K'0, fun i sign j h => ?_, raws, steps⟩
  show nextLift (D.ofEval (E₀ i)) sign j = mark i sign ⟨j.val + 1, h⟩
  rw [nextLift, dite_eq_left h, ← lifts i]
  rfl

/-- The context's actual safe column pays the symbol at each demanded
label of the tail. The symbol request is extended to the same
backstep as the context occurrence. -/
theorem exists_symbol_column_payments (stable : SymbolBackstepStable T)
    {theta : PacketRequest m n k b → ℝ} (sources : OwningSymbolFactorTransport T theta)
    (tail : TailRequest p R) (extension : Q.GrowthExtension R) (guarded : TailUsesGuarded R)
    (pays : (T.demand R tail).Refines W) (common : CommonFar A A.threshold) {K : ℝ}
    (growth : PacketLabelGrowth A E (T.demand R tail) K) (side : T.sideNeed R K ≤ R.minimumSideWeight)
    {d : ℕ} (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ d → w ∈ Q.derivatives) :
    ∃ (H : RateThreshold m) (K' : ℝ), CommonFar A H ∧ 0 < K' ∧
      ∀ i u, SafeColumn (E i) B.threshold B.constant u →
        ∀ sign j (α : Space j.val) z, z ∈ ((A.test i).geometry.room sign j).belowSide →
          (A.test i).InWindow H z.re → ColumnPoint (A.test i) u sign j z →
          (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ Q.labels →
          ∀ (tag : Tag) (x : ComplexSpace (n + k)) (size mass : ℝ),
            (E i).lift sign j = tag → (A.test i).input z = x →
            LiftedBound (T.atlas.raw sign ⟨j.castSucc, α⟩) tag x d size mass →
              LiftedBound (T.atlas.raw sign ⟨j.castSucc, α⟩) tag x d
                (Real.exp (K' * (((A.test i).geometry.determination sign j).scale j z).re)) mass := by
  have hc : R.backstep ≤ W.backstep := by
    have h := pays.2.2.2.2.2.2.2.2.2.2.1
    rwa [(T.demand_loose R tail).backstep] at h
  let R' := R.withBackstep W.backstep hc
  have tail' : TailRequest p R' := tail
  have demand : T.demand R' tail' = _ := stable.demand R tail W.backstep hc tail'
  have pays' : (T.demand R' tail').Refines W := by
    rw [demand]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, h12, h13, h14⟩ := pays
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, le_rfl, h12, h13, h14⟩
  have growth' : PacketLabelGrowth A E (T.demand R' tail') K := by
    rw [demand]
    obtain ⟨H, listed, g⟩ := growth
    exact ⟨H, listed, ⟨g.raw_growth, g.side_growth, g.background_raw_growth, g.background_raw_side⟩⟩
  have side' : T.sideNeed R' K ≤ R'.minimumSideWeight := (stable.side R W.backstep hc K).trans_le side
  obtain ⟨X, factors⟩ := sources R' tail' guarded W pays' ι A E B K growth' side'
  refine ⟨X.threshold, X.constant, commonFar_of_listed common X.threshold_expressions, X.constant_positive,
    fun i u safe sign j α z below ready point label tag x size mass mark input prior => ?_⟩
  have all w hw := extension.refines.2.2.1 (words w hw)
  have asked : (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ (requestedTailRequest p R').labels :=
    Finset.mem_union_left _ (extension.refines.1 label)
  exact tail_paid_at_safe_column X factors.pointwise rfl safe below ready point asked all mark input prior

/-- Read the original context symbols from the safe column and
the growth of its restricted occurrence in the selected reply. -/
theorem exists_retained_symbol_column_payments (D : ProductRoom C) (data : PacketData C)
    {E₀ : ∀ i, PacketEvaluation D.core (A.test i)} (B₀ : DifferentiatedPacketBounds A E₀)
    (tail : TailRequest p R) (extension : Q.GrowthExtension R) (guarded : TailUsesGuarded R)
    (pays : ((retainedSymbols C data p slot).demand R tail).Refines W) (common : CommonFar A A.threshold) {K : ℝ}
    (growth : PacketLabelGrowth A E₀ ((retainedSymbols C data p slot).demand R tail) K)
    (side : (retainedSymbols C data p slot).sideNeed R K ≤ R.minimumSideWeight)
    {d : ℕ} (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ d → w ∈ Q.derivatives) :
    ∃ (H : RateThreshold m) (K' : ℝ), CommonFar A H ∧ 0 < K' ∧
      ∀ i u, SafeColumn (E₀ i) B₀.threshold B₀.constant u →
        ∀ sign j (α : Space j.val) z, z ∈ ((A.test i).geometry.room sign j).belowSide →
          (A.test i).InWindow H z.re → ColumnPoint (A.test i) u sign j z →
          (sign, (⟨j.castSucc, α⟩ : PacketLabel m)) ∈ Q.labels →
          ∀ (tag : Tag) (x : ComplexSpace (n + k)) (size mass : ℝ), (E₀ i).lift sign j = tag → (A.test i).input z = x →
            let f := (retainedSymbols C data p slot).atlas.raw sign ⟨j.castSucc, α⟩
            LiftedBound f tag x d size mass →
              LiftedBound f tag x d (Real.exp (K' * (((A.test i).geometry.determination sign j).scale j z).re)) mass := by
  obtain ⟨theta, _, factor, stable⟩ := retainedSymbols_sources C data p slot
  obtain ⟨H, K', commonH, positive, write⟩ := exists_symbol_column_payments stable factor tail extension guarded pays common
    (B := D.ofDifferentiatedBounds B₀) (D.ofLabelGrowth growth) side words
  refine ⟨H, K', commonH, positive, fun i u safe sign j α z below ready pt asked tag x size mass mark input prior => ?_⟩
  have clean : SafeColumn (D.ofEval (E₀ i)) (D.ofDifferentiatedBounds B₀).threshold (D.ofDifferentiatedBounds B₀).constant u :=
    ⟨safe.growth, safe.entering, safe.background_growth, safe.background_entering⟩
  exact write i u clean sign j α z below ready pt asked tag x size mass mark input prior

#print axioms exists_symbol_column_payments
#print axioms symbol_reads_at_sourceFloor
#print axioms symbol_paid_at_sourceFloor_of_restricted
#print axioms exists_retained_symbol_column_payments

end Hilbert16.CleanRoom.Series
