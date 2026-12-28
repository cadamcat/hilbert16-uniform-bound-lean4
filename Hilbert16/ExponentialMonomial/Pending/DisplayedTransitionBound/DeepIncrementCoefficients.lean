import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DependentPower
import Hilbert16.ExponentialMonomial.DisplayedFactorTransitionData
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.CoreChildrenActualTruncation
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Coefficients of exact deep background increments -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {m d : ℕ}

/-- The positive increment has exactly one term at each retained positive
child exponent, regardless of the order of the finite child list. -/
theorem BandExpansion.backgroundIncrement_coeffAt_membership
    (K : BandChildren m d) (l : Fin m) (c : ℝ) :
    TaylorSeries.coeffAt c (backgroundIncrement K l) =
      if 0 < c ∧ c ∈ K.kids l 0 then
        [TaylorTerm.factor l (Fin.snoc (0 : Space d) c)] else [] := by
  have hfilter : ∀ (xs : List ℝ), xs.Nodup →
      xs.filter (fun a => decide (a = c)) = if c ∈ xs then [c] else [] := by
    intro xs hn
    induction xs with
    | nil => simp
    | cons a xs ih =>
      have hnd := List.nodup_cons.mp hn
      by_cases hac : a = c
      · subst a
        have htail : xs.filter (fun a => decide (a = c)) = [] :=
          List.eq_nil_iff_forall_not_mem.mpr fun x hx =>
            hnd.1 ((decide_eq_true_eq.mp (List.mem_filter.mp hx).2) ▸ (List.mem_filter.mp hx).1)
        simp [htail]
      · simp [hac, Ne.symm hac, ih hnd.2]
  have hmap (xs : List ℝ) :
      ((xs.map fun a => (a, TaylorTerm.factor l (Fin.snoc (0 : Space d) a))).filter
        (fun p => decide (p.1 = c))).map Prod.snd =
      (xs.filter fun a => decide (a = c)).map
        (fun a => TaylorTerm.factor l (Fin.snoc (0 : Space d) a)) := by
    induction xs with
    | nil => rfl
    | cons a xs ih => by_cases hac : a = c <;> simp [hac, ih]
  unfold TaylorSeries.coeffAt backgroundIncrement
  rw [hmap, hfilter _ ((K.kids l 0).nodup_toList.filter _)]
  simp only [List.mem_filter, Finset.mem_toList, decide_eq_true_eq]
  by_cases h : 0 < c ∧ c ∈ K.kids l 0
  · simp [h.1, h.2]
  · have h' : ¬(c ∈ K.kids l 0 ∧ 0 < c) := fun hc => h ⟨hc.2, hc.1⟩
    simp [h, h']

variable {Tag : Type} {n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Filtering an exact deeper zero-prefix truncation recovers the original
core children at every shallower cutoff. -/
theorem coreZeroChildren_eq_deepChildren_filter
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (l : Fin m)
    (L : ℝ) (hL : L ≤ max 0 t.budget + displayedTransitionDepth C γ t) :
    (coreChildren C t.sign t.band.val t.band.isLt L).kids l 0 =
      ((deepChildren C γ scaleCoeff scaleRep h_src A E B t ht).kids l 0).filter (fun a => a < L) := by
  have hzero : ¬(0 : Space t.band.val) ≠ 0 := by simp
  dsimp [deepChildren]
  rw [dite_eq_right hzero]
  exact coreChildren_eq_actualTruncation_filter C l t.sign t.band 0
    (max 0 t.budget + displayedTransitionDepth C γ t) L
    (displayedBackgroundDeepTransition C γ scaleCoeff scaleRep h_src A E B t ht l).truncation hL

/-- The original and actual deep positive increments agree at every
coefficient below the original child cutoff. -/
theorem backgroundIncrement_core_eq_deep_below
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (v : TermValuation m (t.band.val + 1))
    (L : ℝ) (hL : L ≤ max 0 t.budget + displayedTransitionDepth C γ t) (l : Fin m) :
    TaylorSeries.CoefficientsEqBelow v L
      (BandExpansion.backgroundIncrement (coreChildren C t.sign t.band.val t.band.isLt L) l)
      (BandExpansion.backgroundIncrement (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht) l) := by
  intro c hc
  unfold TaylorSeries.coefficientValue
  rw [BandExpansion.backgroundIncrement_coeffAt_membership,
    BandExpansion.backgroundIncrement_coeffAt_membership,
    coreZeroChildren_eq_deepChildren_filter C γ scaleCoeff scaleRep h_src A E B t ht l L hL]
  simp [Finset.mem_filter, hc]

end Hilbert16.ExponentialMonomial
