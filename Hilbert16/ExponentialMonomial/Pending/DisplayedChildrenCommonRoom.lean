import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.CommonTaylorRooms
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedFamilyGrowth
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.TaylorCoverage
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # One common room for actual nonterminal displayed children -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- The selected child is read at the parent fringe through its listed use.
Source: 03-separation.tex:132–147 and 04-calculus.tex:101–109,291–306. -/
theorem displayed_child_at_fringe {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T)
    (t : TransitionRequest m) (ht : t ∈ R.transitions)
    {z : ℂ} (hz : z ∈ (T.geometry.room t.sign t.band).fringe)
    (cover : T.CoverAt E.domain E.backgroundRawDomain z)
    {a : ℝ} (ha : a ∈ (sourcePrefixTruncation (displayedPacketTree F C γ scaleCoeff)
      t.sign t.band t.prefixValues t.budget).terms) :
    z ∈ (displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src E).domain
      t.sign (PacketLabel.child t.band t.prefixValues a) :=
  (displayedEvaluationOfBase_coverAt F C γ scaleCoeff scaleRep h_src E cover).1 _ _
    (Or.inr ⟨_, mem_sourceUses_of_base F C γ scaleCoeff scaleRep R
      (child_mem_baseUses F C γ scaleCoeff R ht ha), rfl, rfl, rfl,
      Or.inr (Or.inl ⟨rfl, rfl⟩),
      ⟨T.mem_weaken_domain_of_backstep
        (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src) rfl hz.1, hz.2⟩⟩)

/-- The retained children share a representative at the given point. The
domain of each child there supplies exactly its Taylor factors.
Source: 03-separation.tex:132–147 and 04-calculus.tex:95–109,291–306,315–354. -/
theorem exists_displayedChildren_commonRoom {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T)
    (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (hnext : t.band.val + 1 < m) {z : ℂ}
    (hz : z ∈ (T.geometry.room t.sign t.band).fringe)
    (cover : T.CoverAt E.domain E.backgroundRawDomain z) :
    ∃ S : TaylorRoom C t.sign ⟨t.band.val + 1, hnext⟩
        (displayedChildrenTerms C γ scaleCoeff t hnext),
      T.input z ∈ S.domain ∧ S.room.lift = E.lift t.sign ⟨t.band.val + 1, hnext⟩ := by
  classical
  let j : Fin m := ⟨t.band.val + 1, hnext⟩
  have hzj : z ∈ (T.geometry.room t.sign j).domain :=
    T.geometry.fringe_overlap t.sign t.band hnext hz
  have hfac : ∀ f ∈ termFactors (displayedChildrenTerms C γ scaleCoeff t hnext),
      z ∈ E.backgroundRawDomain f.1 t.sign ⟨j.castSucc, f.2⟩ := by
    intro f hf
    have hf_flat : f ∈ (displayedChildrenTerms C γ scaleCoeff t hnext).flatMap
        TaylorTerm.factors := List.mem_toFinset.mp hf
    rcases List.mem_flatMap.mp hf_flat with ⟨τ, hτ, hfτ⟩
    have hτ' : τ ∈ (sourcePrefixTruncation
        (displayedPacketTree F C γ scaleCoeff) t.sign t.band t.prefixValues t.budget).terms.toList.flatMap
        (fun a => displayedTerms C γ t.sign j (Fin.snoc t.prefixValues a)) := by
      simpa [displayedChildrenTerms, j] using hτ
    rcases List.mem_flatMap.mp hτ' with ⟨a, ha, hτa⟩
    have ha' : a ∈ (sourcePrefixTruncation
        (displayedPacketTree F C γ scaleCoeff) t.sign t.band t.prefixValues t.budget).terms :=
      Finset.mem_toList.mp ha
    let α : Space j.val := Fin.snoc t.prefixValues a
    have htermfac : f ∈ termFactors (displayedTerms C γ t.sign j α) := by
      change f ∈ termFactors (displayedTerms C γ t.sign j (Fin.snoc t.prefixValues a))
      exact mem_termFactors hτa hfτ
    have child := displayed_child_at_fringe C γ scaleCoeff scaleRep h_src E t ht hz cover ha'
    exact displayed_factor_mem F C γ scaleCoeff scaleRep h_src E
      (sign := t.sign) (j := j) (α := α) child f htermfac
  obtain ⟨r⟩ := taylorLifted_coverage_at E t.sign j
    (displayedChildrenTerms C γ scaleCoeff t hnext) hzj hfac
  exact ⟨r.representative, by simpa [taylorLifted] using r.contains,
    by simpa [taylorLifted] using r.same_lift⟩

end Hilbert16.ExponentialMonomial
