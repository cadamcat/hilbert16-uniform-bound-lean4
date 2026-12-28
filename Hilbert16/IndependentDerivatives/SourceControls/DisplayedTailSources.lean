import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedRawInput
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.SourceControls.BaseRawInputOrigins
import Hilbert16.IndependentDerivatives.SourceControls.DisplayedSourcePullback
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.TailWindow
/-! # Actual displayed defects as sums of original packet sources

Source: 03-separation.tex:174–204; 04-calculus.tex:288–354,407–452.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols
  Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Regard the actual displayed evaluation as a tail evaluation along the
original test, with its unchanged input and determinations.
Source: 04-calculus.tex:288–354,407–452. -/
def displayedTailEvaluationOfBase (C : PacketCore Tag F n b) (gamma : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j l, OrdinaryCoefficient n b (scaleCoeff sign j l))
    {R W : PacketRequest m n k b}
    (hsrc : (displayedSourceRequest F C gamma scaleCoeff scaleRep R).Refines W)
    {T : PacketTest F n b W} (E : PacketEvaluation C T) :
    TailEvalOn (displayedMergeRequest F C gamma scaleCoeff scaleRep R W)
      (displayedCore F C gamma scaleCoeff scaleRep).toPacketAtlas E :=
  let out := displayedEvaluationOfBase F C gamma scaleCoeff scaleRep hsrc E
  { room := T.tailRoom_of_backstep le_rfl
    coverageThreshold := out.coverageThreshold
    coverage_ready := out.coverage_ready
    domain := out.domain
    domain_open := out.domain_open
    raw := out.raw
    lift := out.raw_lift
    terminal_lift := out.raw_terminal_lift
    requested := fun sign j α ha _ hz => out.requested_band sign j α ha hz
    domain_uses := fun u hu hnone hguard => by
      have h := out.requested_domains u hu
      simp only [hnone] at h
      intro z hz
      exact h hguard hz }

/-- Pull back every term of the actual displayed raw decomposition using
that term's full original-source certificate. The sum is the defect of the
same displayed evaluation, rather than an independently selected output.
Source: 03-separation.tex:174–204; 04-calculus.tex:288–354,407–452. -/
def displayedTailSourcesOfBase (C : PacketCore Tag F n b) (gamma : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j l, OrdinaryCoefficient n b (scaleCoeff sign j l))
    {R W : PacketRequest m n k b}
    (hsrc : (displayedSourceRequest F C gamma scaleCoeff scaleRep R).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (H : DisplayedBaseRawInputWithOrigins C gamma scaleCoeff scaleRep hsrc ι A E B)
    (i : ι) (sign : Bool) (j : Fin m) (alpha : Space j.val)
    (ha : (displayedMergeRequest F C gamma scaleCoeff scaleRep R W).RequestedMainLabel
      sign ⟨j.castSucc, alpha⟩)
    (word : List (ComplexDerivativeSlot (n + k)))
    (hw : word ∈ (displayedMergeRequest F C gamma scaleCoeff scaleRep R W).derivatives)
    (direction : DefectDirection (n + k)) :
    TailSourcesOn (displayedTailEvaluationOfBase C gamma scaleCoeff scaleRep hsrc (E i))
      sign j alpha word direction ⟨B.threshold.comparisons ++ H.rawThreshold.comparisons⟩ := by
  let hreq : RequestedSourceObject (displayedMergeRequest F C gamma scaleCoeff scaleRep R W)
      sign j (.raw sign ⟨j.castSucc, alpha⟩ :
        PacketAtom (displayedCore F C gamma scaleCoeff scaleRep)) := Or.inl ⟨alpha, rfl, ha⟩
  let dec := H.rawSources i sign j sign ⟨j.castSucc, alpha⟩ hreq word hw direction
  exact {
    count := dec.count
    cutoff := fun _ c => ⟨(E i).cutoffDomain c, (E i).cutoff c⟩
    source := fun q => displayedRawSourcePullback C gamma scaleCoeff scaleRep hsrc A E B H
      i sign j sign ⟨j.castSucc, alpha⟩ hreq word hw direction q
    domain := fun _ hz => dec.atom_domain
      ⟨⟨hz.1.1, hz.1.2.1, fun e he => hz.1.2.2 e (List.mem_append_right _ he)⟩, hz.2⟩
    exact_sum := by
      intro z hz
      have hO : H.rawThreshold.Ready (A.test i).path z.re :=
        fun e he => hz.1.2.2 e (List.mem_append_right _ he)
      change liftedDefect
        ((displayedEvaluationOfBase F C gamma scaleCoeff scaleRep hsrc (E i)).raw
          sign ⟨j.castSucc, alpha⟩) word direction z = _
      refine (dec.exact_sum z ⟨⟨hz.1.1, hz.1.2.1, hO⟩, hz.2⟩).trans (Finset.sum_congr rfl fun q _ => ?_)
      have hvalue : ∀ (s : PacketSourceIndex B.toUniformPacketBounds)
          (hmem : s.member = i) (hsign : s.sign = sign) (hband : s.band = j)
          (hcost : (dec.source q).cost = s.term.cost)
          (hactive : ∀ z ∈ ((A.test i).geometry.room sign j).domain,
            H.rawThreshold.Ready (A.test i).path z.re →
            (dec.source q).value z ≠ 0 → z ∈ s.active),
          (retainedSourcePullbackAtIndex
            (displayedMergeRequest_refines_right F C gamma scaleCoeff scaleRep R W hsrc) rfl
            A E B.toUniformPacketBounds i sign j (dec.source q) s hmem hsign hband
            hcost hactive).value z = (dec.source q).value z := by
        intro s hmem hsign hband hcost hactive
        have inRoom : z ∈ ((A.test i).geometry.room sign j).domain :=
          (A.test i).geometry.restrictStart_domain_subset _
            (displayedTailEvaluationOfBase C gamma scaleCoeff scaleRep hsrc (E i)).room.angles hz.1.1.1
        cases hmem
        cases hsign
        cases hband
        exact if_pos ⟨inRoom, hO⟩
      dsimp only [displayedRawSourcePullback, displayedSourcePullbackOfOrigin]
      exact (hvalue _ _ _ _ _ _).symm
    root_count := dec.root_count }

end Hilbert16.IndependentDerivatives
