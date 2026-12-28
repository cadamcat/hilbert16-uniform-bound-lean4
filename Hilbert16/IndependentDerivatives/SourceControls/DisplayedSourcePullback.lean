import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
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
import Hilbert16.ExponentialMonomial.SourceControls.RawSourceOrigins
import Hilbert16.IndependentDerivatives.SourceControls.PreparedSourcePullback
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Displayed sources pulled back through their actual original indices

Source: 03-separation.tex:174–204; 04-calculus.tex:288–354,407–452.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols
  Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Pull back through the specified original source index, transporting only
its member, sign and band. Its whole mechanism and cost are retained.
Source: 03-separation.tex:174–204; 04-calculus.tex:407–452. -/
def retainedSourcePullbackAtIndex {C Q : PacketCore Tag F n b}
    {R W : PacketRequest m n k b} (hRW : R.Refines W) (hback : R.backstep = W.backstep) {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : UniformPacketBounds A E) (i : ι) (sign : Bool) (j : Fin m)
    {HO : RateThreshold m} {E' : PacketEvaluation Q ((A.test i).weaken hRW)}
    (out : PacketSource E' sign j HO) (s : PacketSourceIndex B)
    (hmember : s.member = i) (hsign : s.sign = sign) (hband : s.band = j)
    (hcost : out.cost = s.term.cost)
    (hactive : ∀ z ∈ ((A.test i).geometry.room sign j).domain,
      HO.Ready (A.test i).path z.re → out.value z ≠ 0 → z ∈ s.active) :
    PacketSource (E i) sign j ⟨B.threshold.comparisons ++ HO.comparisons⟩ := by
  cases hmember
  cases hsign
  cases hband
  exact retainedSourcePullback hRW hback s.term out hcost
    (fun z hz hr hv => (hactive z hz hr hv).2)

/-- Select the original index from the full displayed origin certificate
once, then construct the source using that same index and its retained cost.
Source: 03-separation.tex:174–204; 04-calculus.tex:407–452. -/
def displayedSourcePullbackOfOrigin {C Q : PacketCore Tag F n b}
    {R W : PacketRequest m n k b} (hRW : R.Refines W) (hback : R.backstep = W.backstep) {ι : Type}
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : UniformPacketBounds A E) (i : ι) (sign : Bool) (j : Fin m)
    {HO : RateThreshold m} {lambda : ℝ}
    {E' : PacketEvaluation Q ((A.test i).weaken hRW)} (out : PacketSource E' sign j HO)
    (origin : DisplayedSourceOrigin B i sign j HO lambda out) :
    PacketSource (E i) sign j ⟨B.threshold.comparisons ++ HO.comparisons⟩ :=
  retainedSourcePullbackAtIndex hRW hback A E B i sign j out (Classical.choose origin)
    (Classical.choose_spec origin).1 (Classical.choose_spec origin).2.1
    (Classical.choose_spec origin).2.2.1 (Classical.choose_spec origin).2.2.2.2.1
    (Classical.choose_spec origin).2.2.2.2.2.2.2

/-- Pull back the actual raw-source term selected with the stronger displayed
input. Its original index is selected from that same input's origin field.
Source: 03-separation.tex:174–204; 04-calculus.tex:288–354,407–452. -/
def displayedRawSourcePullback (C : PacketCore Tag F n b) (gamma : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j l, OrdinaryCoefficient n b (scaleCoeff sign j l))
    {R W : PacketRequest m n k b}
    (hsrc : (displayedSourceRequest F C gamma scaleCoeff scaleRep R).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (H : DisplayedBaseRawInputWithOrigins C gamma scaleCoeff scaleRep hsrc ι A E B)
    (i : ι) (sign : Bool) (j : Fin m) (rawSign : Bool) (alpha : PacketLabel m)
    (ha : RequestedSourceObject (displayedMergeRequest F C gamma scaleCoeff scaleRep R W)
      sign j (.raw rawSign alpha : PacketAtom (displayedCore F C gamma scaleCoeff scaleRep)))
    (word : List (ComplexDerivativeSlot (n + k)))
    (hw : word ∈ (displayedMergeRequest F C gamma scaleCoeff scaleRep R W).derivatives)
    (direction : DefectDirection (n + k))
    (q : Fin (H.rawSources i sign j rawSign alpha ha word hw direction).count) :
    PacketSource (E i) sign j ⟨B.threshold.comparisons ++ H.rawThreshold.comparisons⟩ :=
  displayedSourcePullbackOfOrigin
    (displayedMergeRequest_refines_right F C gamma scaleCoeff scaleRep R W hsrc) rfl
    A E B.toUniformPacketBounds i sign j
    ((H.rawSources i sign j rawSign alpha ha word hw direction).source q)
    (H.origin i sign j rawSign alpha ha word hw direction q)

end Hilbert16.IndependentDerivatives
