import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.Pending.DisplayedTermsLabelTerms
import Hilbert16.ExponentialMonomial.Pending.TaylorPrefixExpansionRegroup
import Hilbert16.ExponentialMonomial.Pending.TaylorSourceChildrenExpansion
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.TaylorChildren
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorValues
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Displayed child coefficients in the actual finite source expansion -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Classical
open Hilbert16.Blueprint Hilbert16.PacketCalculus

private theorem displayedTerms_eq_labelTerms_aux
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (γ : Space m) (sign : Bool) (band : Fin m)
    (α : Space band.val) :
    displayedTerms C γ sign band α =
      labelTerms C γ sign band.val band.isLt.le α := by
  rcases band with ⟨d, hd⟩
  unfold displayedTerms
  split_ifs with h0 hagree
  · subst h0
    rfl
  · have hα : α = prefixOf γ d hd.le := by
      funext i
      simp only [prefixOf]
      exact (hagree i).trans (congrArg γ (Fin.ext rfl))
    rw [hα, labelTerms_onPath C γ sign d hd.le]
    have hrate : tailExponent γ ⟨d, hd⟩ = fun l => if d ≤ l.val then γ l else 0 := by
      funext l
      by_cases hv : l.val < d
      · simp [tailExponent, show l < (⟨d, hd⟩ : Fin m) from (Fin.lt_def).mpr hv,
          show ¬ d ≤ l.val from (Nat.not_le).mpr hv]
      · simp [tailExponent, show ¬ l < (⟨d, hd⟩ : Fin m) from mt (Fin.lt_def).mp hv,
          show d ≤ l.val from (Nat.not_lt).mp hv]
    simp [TaylorTerm.monomial, mainTerm, hrate]
  · exact congrArg (fun h : d ≤ m => labelTerms C γ sign d h α) (Subsingleton.elim _ _)

private theorem childTermsAt_eq_labelTerms_snoc
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (γ : Space m) (sign : Bool) (j : Fin m)
    (α : Space j.val) (a : ℝ) :
    childTermsAt C γ sign j α a =
      labelTerms C γ sign (j.val + 1) j.isLt (Fin.snoc α a) := by
  unfold childTermsAt prefixTerms
  rw [labelTerms_succ, Fin.init_snoc, Fin.snoc_last]

private theorem childTermsAt_eq_displayedTerms
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (γ : Space m) (sign : Bool) (j : Fin m)
    (α : Space j.val) (a : ℝ) (hnext : j.val + 1 < m) :
    childTermsAt C γ sign j α a =
      displayedTerms C γ sign ⟨j.val + 1, hnext⟩ (Fin.snoc α a) := by
  rw [childTermsAt_eq_labelTerms_snoc, displayedTerms_eq_labelTerms_aux]

/-- At a nonterminal next band the formal finite expansion has the displayed
child term lists in one common valuation. Apply the source-child regrouping,
then displayedTerms_eq_labelTerms at the next band. Its successor labelTerms
equation, Fin.init_snoc and Fin.snoc_last identify childTermsAt exactly. This
is an identity for every valuation and extracted rate, before any estimates.
Source: 04-calculus.tex:245–277,291–308,315–346. -/
theorem prefixExpansion_value_eq_displayedChildren {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b)
    (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (t : TransitionRequest m) (hnext : t.band.val + 1 < m)
    (v : TermValuation m (t.band.val + 1)) (Z : ℂ) :
    TaylorSeries.value v Z (prefixExpansion C γ t.sign t.band t.prefixValues
      (sourcePrefixTruncation (displayedPacketTree F C γ scaleCoeff)
        t.sign t.band t.prefixValues t.budget).cutoff) =
      ∑ a ∈ (sourcePrefixTruncation (displayedPacketTree F C γ scaleCoeff)
        t.sign t.band t.prefixValues t.budget).terms,
        TaylorSeries.weight Z a *
          ((displayedTerms C γ t.sign ⟨t.band.val + 1, hnext⟩
            (Fin.snoc t.prefixValues a)).map fun τ => τ.value v).sum := by
  set trunc := sourcePrefixTruncation (displayedPacketTree F C γ scaleCoeff)
    t.sign t.band t.prefixValues t.budget
  rw [prefixExpansion_value_eq_children]
  refine Finset.sum_congr ?_ ?_
  · ext a
    constructor
    · intro ha
      rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_Iic] at ha
      rcases ha with ⟨⟨hchild, _⟩, hlt⟩
      exact (trunc.exact_terms a).mpr ⟨hchild, hlt⟩
    · intro ha
      obtain ⟨hchild, hlt⟩ := (trunc.exact_terms a).mp ha
      rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_Iic]
      exact ⟨⟨hchild, hlt.le⟩, hlt⟩
  · intro a _
    rw [childTermsAt_eq_displayedTerms C γ t.sign t.band t.prefixValues a hnext]

end Hilbert16.ExponentialMonomial
