import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.DisplayedTermSourceDepth
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.FactorCutoffError
import Hilbert16.ExponentialMonomial.Pending.TaylorMinExponentLowerBound
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorCoefficientData
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # The actual finite factor minimum fits the frozen source depth -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- The sentinel minimum retains every nonpositive lower bound, including
when the finite series is empty. -/
theorem TaylorSeries.le_min_zero_minExponent {m d : ℕ} (P : TaylorSeries m d)
    {L : ℝ} (hL : L ≤ 0) (hP : LowerBound L P) : L ≤ min 0 (minExponent P) := by
  refine le_min hL ?_
  have hfold : ∀ xs : List ℝ, (∀ a ∈ xs, L ≤ a) → L ≤ xs.foldr min 1 := by
    intro xs
    induction xs with
    | nil => intro _; simpa using hL.trans (by norm_num : (0 : ℝ) ≤ 1)
    | cons a xs ih =>
      intro ha
      exact le_min (ha a List.mem_cons_self) (ih fun b hb => ha b (List.mem_cons_of_mem a hb))
  exact hfold _ (by intro a ha; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha; exact hP p hp)

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The minimum used by the original adjusted cutoff dominates the sum of
the actual atlas support lower bounds. -/
theorem deepFactorProduct_minimum_ge
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (τ : TaylorTerm m t.band.val) :
    (τ.factors.map fun f => atlasChildLower C t.sign t.band.val t.band.isLt f.1 f.2).sum ≤
      min 0 (TaylorSeries.minExponent
        (BandExpansion.factorProduct (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht) τ)) := by
  apply TaylorSeries.le_min_zero_minExponent
  · have hn : ∀ f : Fin m × Space t.band.val, atlasChildLower C t.sign t.band.val t.band.isLt f.1 f.2 ≤ 0 := by
      intro f
      unfold atlasChildLower
      rw [Finset.fold_min_le]
      exact Or.inl le_rfl
    induction τ.factors with
    | nil => simp
    | cons f fs ih => simpa only [List.map_cons, List.sum_cons] using add_nonpos (hn f) ih
  · exact BandExpansion.factors_lowerBound _ _
      (deepChildren_bound C γ scaleCoeff scaleRep h_src A E B t ht) τ.factors

/-- The full deep source error still has two units beyond the requested
budget after multiplication by the extracted weight and finite product. -/
theorem deepFactorProduct_minimum_depth_ge
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (τ : TaylorTerm m t.band.val)
    (hτ : τ ∈ displayedTerms C γ t.sign t.band t.prefixValues) :
    t.budget + 2 ≤ max 0 t.budget + displayedTransitionDepth C γ t + τ.rate t.band +
      min 0 (TaylorSeries.minExponent
        (BandExpansion.factorProduct (deepChildren C γ scaleCoeff scaleRep h_src A E B t ht) τ)) := by
  have hdepth := displayedTerm_sourceDepth C γ t τ hτ
  have hmin := deepFactorProduct_minimum_ge C γ scaleCoeff scaleRep h_src A E B t ht τ
  unfold coreKidShift at hdepth
  have hterm := min_le_right (0 : ℝ) (termLower C t.sign t.band.val t.band.isLt τ)
  unfold termLower at hdepth hterm
  linarith [le_max_right (0 : ℝ) t.budget]

end Hilbert16.ExponentialMonomial
