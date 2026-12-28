import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedFamilyGrowth
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedSources
import Hilbert16.ExponentialMonomial.SourceControls.RawSourceOrigins
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Original raw-source requests reduce to the same-sign nonterminal labels -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- Reduce a requested raw atom to its same-sign nonterminal label by
unfolding RequestedSourceObject and using PacketAtom.raw injectivity.
Transport the entire stronger datum along the sign and label equalities,
keeping its decomposition, both factors and original source together.
Source: 04-calculus.tex:95–109,407–452. -/
theorem displayedRequestedRawSourceData_with_origins {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b) (gamma : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C gamma scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    {kappa kappa' : ℝ}
    (hL : DisplayedRawLoss F C gamma scaleCoeff scaleRep h_src A E B kappa kappa')
    (H : RateThreshold m) (lambda K : ℝ)
    (canonical : ∀ (i : ι) (sign : Bool) (band : Fin m) (alpha : Space band.val),
      (displayedMergeRequest F C gamma scaleCoeff scaleRep R Q).RequestedMainLabel
        sign ⟨band.castSucc, alpha⟩ →
      ∀ (word : List (ComplexDerivativeSlot (n + k))),
      word ∈ (displayedMergeRequest F C gamma scaleCoeff scaleRep R Q).derivatives →
      ∀ direction : DefectDirection (n + k),
        Nonempty (DisplayedRawSourceDataWithOrigins C gamma scaleCoeff scaleRep h_src A E B hL
          i sign band sign ⟨band.castSucc, alpha⟩ word direction H lambda K)) :
    ∀ (i : ι) (sign : Bool) (band : Fin m) (rawSign : Bool) (label : PacketLabel m),
      RequestedSourceObject (displayedMergeRequest F C gamma scaleCoeff scaleRep R Q) sign band
        (PacketAtom.raw rawSign label : PacketAtom (displayedCore F C gamma scaleCoeff scaleRep)) →
      ∀ (word : List (ComplexDerivativeSlot (n + k))),
      word ∈ (displayedMergeRequest F C gamma scaleCoeff scaleRep R Q).derivatives →
      ∀ direction : DefectDirection (n + k),
        Nonempty (DisplayedRawSourceDataWithOrigins C gamma scaleCoeff scaleRep h_src A E B hL
          i sign band rawSign label word direction H lambda K) := by
  intro i sign band rawSign label hRequested word hword direction
  have hraw : ∃ alpha : Space band.val, rawSign = sign ∧
      label = ⟨band.castSucc, alpha⟩ ∧
        (displayedMergeRequest F C gamma scaleCoeff scaleRep R Q).RequestedMainLabel
          sign ⟨band.castSucc, alpha⟩ := by
    unfold RequestedSourceObject at hRequested
    rcases hRequested with ⟨alpha, heq, hmem⟩ | ⟨_, heq⟩ | ⟨_, _, heq, _⟩
    · simp only [PacketAtom.raw.injEq] at heq
      exact ⟨alpha, heq.1, heq.2, hmem⟩
    · simp only [reduceCtorEq] at heq
    · simp only [reduceCtorEq] at heq
  rcases hraw with ⟨alpha, hsign, hlabel, hmem⟩
  subst rawSign
  subst label
  exact canonical i sign band alpha hmem word hword direction

end Hilbert16.ExponentialMonomial
