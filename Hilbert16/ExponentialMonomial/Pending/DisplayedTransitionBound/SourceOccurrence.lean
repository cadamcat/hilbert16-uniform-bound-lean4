import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.DisplayedTermsLabelTerms
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SourceChildGrowth
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TermComplexity
import Hilbert16.ExponentialMonomial.TaylorChildren
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Raw factor counts of original retained source occurrences -/

noncomputable section

open Classical

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The special displayed root and on-path definitions preserve the
literal child term list, including every original occurrence. -/
theorem childTermsAt_eq_displayedTerms_snoc
    (C : PacketCore Tag F n b) (γ : Space m) (sign : Bool) (j : Fin m)
    (α : Space j.val) (a : ℝ) (hnext : j.val + 1 < m) :
    childTermsAt C γ sign j α a =
      displayedTerms C γ sign ⟨j.val + 1, hnext⟩ (Fin.snoc α a) := by
  rw [displayedTerms_eq_labelTerms]
  unfold childTermsAt prefixTerms
  rw [labelTerms_succ, Fin.init_snoc, Fin.snoc_last]

/-- A term occurrence in an original expansion at its defining child
cutoff is an occurrence in that child's displayed coefficient. -/
theorem originalExpansion_mem_displayed_child
    (C : PacketCore Tag F n b) (γ : Space m) (sign : Bool) (j : Fin m)
    (α : Space j.val) (a : ℝ) (hnext : j.val + 1 < m)
    (τ : TaylorTerm m j.val) (hτ : τ ∈ displayedTerms C γ sign j α)
    (σ : TaylorTerm m (j.val + 1))
    (hσ : (a, σ) ∈ BandExpansion.expandTerm F
      (coreChildren C sign j.val j.isLt
        (BandExpansion.childCutoff a + coreKidShift C sign j.val j.isLt τ))
      j.isLt (BandExpansion.childCutoff a) τ) :
    σ ∈ displayedTerms C γ sign ⟨j.val + 1, hnext⟩ (Fin.snoc α a) := by
  rw [← childTermsAt_eq_displayedTerms_snoc C γ sign j α a hnext]
  apply List.mem_flatMap.mpr
  refine ⟨τ, ?_, ?_⟩
  · simpa only [displayedTerms_eq_labelTerms] using hτ
  · apply List.mem_map.mpr
    exact ⟨(a, σ), List.mem_filter.mpr ⟨hσ, by simp⟩, rfl⟩

/-- A nonzero original retained occurrence pays its own raw factor count
through the actual source child request, without replacing a classical
choice of growth constant by a different one. -/
theorem retainedOriginalExpansion_factor_count_le
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (R : PacketRequest m n k b) (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (hnext : t.band.val + 1 < m)
    (hword : ([] : List (ComplexDerivativeSlot (n + k))) ∈ R.derivatives)
    (a : ℝ) (ha : a < max 0 t.budget + 1)
    (τ : TaylorTerm m t.band.val) (hτ : τ ∈ displayedTerms C γ t.sign t.band t.prefixValues)
    (σ : TaylorTerm m (t.band.val + 1)) (hc : σ.coeff ≠ 0)
    (hσ : (a, σ) ∈ BandExpansion.expandTerm F
      (coreChildren C t.sign t.band.val t.band.isLt
        (BandExpansion.childCutoff a + coreKidShift C t.sign t.band.val t.band.isLt τ))
      t.band.isLt (BandExpansion.childCutoff a) τ) :
    (σ.factors.length : ℝ) ≤ displayedRequestConst F C γ
      (displayedSourceChildRequest F C γ scaleCoeff R).labels R.derivatives := by
  have hm := originalExpansion_mem_displayed_child C γ t.sign t.band t.prefixValues a hnext τ hτ σ hσ
  have hchild : a ∈ (displayedPacketTree F C γ scaleCoeff).children t.sign t.band t.prefixValues := by
    change childTermsAt C γ t.sign t.band t.prefixValues a ≠ []
    rw [childTermsAt_eq_displayedTerms_snoc C γ t.sign t.band t.prefixValues a hnext]
    exact List.ne_nil_of_mem hm
  have hsrc : a ∈ (sourcePrefixTruncation (displayedPacketTree F C γ scaleCoeff)
      t.sign t.band t.prefixValues t.budget).terms := by
    apply ((sourcePrefixTruncation _ _ _ _ _).exact_terms a).mpr
    exact ⟨hchild, ha⟩
  have hlabel := displayedSourceChildRequest_child_mem C γ scaleCoeff R t ht hsrc
  have hb := displayedTerm_factor_count_le F C γ t.sign ⟨t.band.val + 1, hnext⟩
    (Fin.snoc t.prefixValues a) σ hm hc
  have hlabel' : (t.sign, ⟨(⟨t.band.val + 1, hnext⟩ : Fin m).castSucc,
      Fin.snoc t.prefixValues a⟩) ∈
      (displayedSourceChildRequest F C γ scaleCoeff R).labels := hlabel
  have hconst := displayedTermConst_le_request F C γ hlabel' hword
  exact hb.trans hconst

end Hilbert16.ExponentialMonomial
