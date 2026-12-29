import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.RetainedExplicitResponseData.ContinueDomains
/-! # Same-index continuation retaining the original angular domains -/

noncomputable section
namespace Hilbert16.RawPackets.FrameDispersal
open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
open Hilbert16.RawPackets Hilbert16.RawPackets.FramePathSupply
open scoped Topology
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}

/-- Use the continued family's actual domain inclusions when certifying its
rebase; the selected histories and the continued family are unchanged.
Source: 03-separation.tex:91–112,413–433; 04-calculus.tex:46–77. -/
theorem retainedFrame_rebaseWithDomains (X : FrameDispersal E)
    (V : PacketAvailability X.core X.plan)
    (hV : ∀ h, JointGood X (V.state h))
    (hall : ∀ s, JointGood X s → ∃ h, V.state h = s)
    (R : PacketRequest m n k b) (S : SelectedHistoryFamily V 2 R)
    (hS : SuppliedFreeCertified X R S)
    (R' : PacketRequest m n k b) (hext : LaterRequestExtension R R')
    (hval : ∀ i sign (j : Fin m) z, z ∈ ((S.family.test i).geometry.room sign j).domain →
      (S.family.test i).ordinary.value z ∈ R'.ordinary.larger)
    (hfit : OrdinaryRoomFits X.core (R.withRoom R'.ordinary) R') :
    ∃ R'' : PacketRequest m n k b,
      R'.Refines R'' ∧ LaterRequestExtension R R'' ∧
      OrdinaryRoomFits X.core (R.withRoom R'.ordinary) R'' ∧
      R''.retainedJoins = R'.retainedJoins ∧ R'.collarWindowConstant ≤ R''.collarWindowConstant ∧
      ∃ minShift : ℝ, 0 ≤ minShift ∧ R''.backstep ≤ R.backstep + minShift ∧
      ∀ shift : ℝ, minShift ≤ shift →
      ∃ S' : SelectedHistoryFamily V 2 R'',
        S'.Exact ∧ S'.StartFloor ∧ S.Successor shift S' ∧ ExpressionsKept S.family S'.family ∧
        (∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor) ∧
        UniformHorizontalPhase S'.family ∧ SuppliedFreeCertified X R'' S' ∧
        S'.GrowthAt R' X.growthBound ∧
        (∀ i sign j, ((S'.family.test i).geometry.room sign j).domain ⊆
          ((S.family.test i).geometry.room sign j).domain) := by
  obtain ⟨⟨_, R₀, hR₀⟩, _⟩ := (hV (S.history 0)).1
  have hR : R = (X.plan R₀).working := (S.request 0).symm.trans hR₀
  subst R
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsub, -⟩ := hext.1
  obtain ⟨σ, hσ0, hσb, hfam⟩ :=
    retainedFrame_continueFamily_with_domains X V hV hall S R' hext hval
      (X.plan_keeps R₀ R' hext hsub hfit) hS.2
  refine ⟨(X.plan R').working, (X.plan R').refines, X.plan_later _ R' hext,
    X.plan_fits R₀ R' hext hsub hfit, X.plan_joins R', (X.plan R').collar_window, σ, hσ0, hσb,
    fun shift hs => ?_⟩
  obtain ⟨S', hex, hfl, hsucc, hkept, hclock, hphase, hstarts, hdomains⟩ := hfam shift hs
  exact ⟨S', hex, hfl, hsucc, hkept, hclock, hphase,
    ⟨suppliedFreeState_exactGrowth X V (fun h => (hV h).1) S' hex, hstarts⟩,
    suppliedFreeState_exactGrowthAt X V (fun h => (hV h).1) S' hex R' (X.plan R').refines, hdomains⟩

end Hilbert16.RawPackets.FrameDispersal
