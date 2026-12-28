import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.FramePolynomial.ConcreteFittedPlan
import Hilbert16.FramePolynomial.Pending.ContextSourceCutDomains
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Plan
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.OrdinaryPacketPackages.Pending.ConcreteChartPlanItems
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanUseCases
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameConcretePlanFixedRooms
import Hilbert16.RawPackets.AtomicFrameConcretePlanSources
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.JointFrameCore
import Hilbert16.RawPackets.JointFrameLists
import Hilbert16.RawPackets.JointFramePlanRoomProvenance
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Transfers
import Hilbert16.Retest.FormalArray
/-! # Native context rooms on fitted inputs

Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–158.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace Hilbert16.FramePolynomial.NativeFiniteRooms
open Set Hilbert16.Blueprint Hilbert16.RawPackets Hilbert16.RawPacketCovers
  Hilbert16.OneRateLayers Hilbert16.OrdinaryPacketPackages

private theorem working_heq
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C₀ C₁ : PacketCore (FlagLift F) F n b)
    (P₀ : ∀ R : PacketRequest m n k b, PlannedPacketRequest C₀ R)
    (P₁ : ∀ R : PacketRequest m n k b, PlannedPacketRequest C₁ R)
    (hc : C₀ = C₁) (hp : HEq P₀ P₁) (R : PacketRequest m n k b) :
    (P₀ R).working = (P₁ R).working := by
  subst C₁
  cases hp
  rfl

private theorem working_sigma
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (D₀ D₁ : Σ C : PacketCore (FlagLift F) F n b, PacketData C)
    (h : D₀ = D₁) (R : PacketRequest m n k b) :
    (D₀.2.plan R).working = (D₁.2.plan R).working := by
  cases h
  rfl

private theorem base_fit
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {β : Type} [Fintype β] (C : PacketCore Tag F n b) (M : β → PacketCore Tag F n b)
    {R R' : PacketRequest m n k b}
    (h : OrdinaryRoomFits (jointFrameCore C M) R R') : OrdinaryRoomFits C R R' := by
  refine ⟨h.1, h.2.1, fun U hU => h.2.2 U ?_⟩
  rcases hU with ⟨t, ht, hn, hU⟩ | ⟨x, hx, hn, hU⟩ | ⟨u, hu, hn, hU⟩
  · exact Or.inl ⟨t, ht, hn, List.mem_append_left _ hU⟩
  · exact Or.inr (Or.inl ⟨x, hx, hn, List.mem_append_left _ hU⟩)
  · exact Or.inr (Or.inr ⟨u, hu, hn, List.mem_append_left _ hU⟩)

variable {a n m extra : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
  {H : AtomicFrameChart A} {X : AtomicFrameContext H} {P : AtomicFrameCohort X}

/-- A whole native context plan keeps a fitted input whenever that input
fits the complete cleared output and lies in the retained fixed box. -/
theorem nativeContext_keeps
    (sources : AtomicFrameCohortConcretePlanSources P)
    (fixed : AtomicFrameCohortConcretePlanFixedRooms sources)
    (hprov : letI := P.finite; JointFramePlanRoomProvenance P.base P.original X.packet) :
    ∃ B : Set (ComplexSpace H.ordinaryCount),
      (∀ R, (X.packet.data.plan R).working.ordinary.larger ⊆ B) ∧
      ∀ R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
        R.ordinary.larger ⊆ X.extension.chartRoomSet → R.ordinary.larger ⊆ B →
        OrdinaryRoomFits X.packet.core (PacketRequest.empty R.ordinary)
          { (X.packet.data.plan R).working with ordinaryDomainRequirements := [] } →
        (X.packet.data.plan R).working.ordinary = R.ordinary := by
  classical
  letI := P.finite
  letI := Fintype.ofFinite P.Index
  rcases hprov with ⟨B, q, rooms, side, hs, hl, hB, hb, hp, _, hinside, hkeep⟩
  have hw (R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point) :=
    working_heq _ _ X.packet.data.plan
      (fun R => roomPlan P.base.core P.original R (raisePlan q P.base.data.plan R)
        (rooms R) (hs R) (hl R) (side R)) P.joint_core hp R
  refine ⟨B, ?_, ?_⟩
  · intro R
    rw [hw R]
    exact hinside R
  · intro R hchart hBfit hfit
    have hchartEq : (X.extension.fitChartRequest R).ordinary = R.ordinary :=
      X.extension.fitChartRoom_of_subset hchart
    have hraisedFit : OrdinaryRoomFits X.packet.core (PacketRequest.empty R.ordinary)
        { (raisePlan q P.base.data.plan R).working with ordinaryDomainRequirements := [] } := by
      rw [hw R] at hfit
      exact hfit
    have hjoint : OrdinaryRoomFits (jointFrameCore P.base.core P.original)
        (PacketRequest.empty R.ordinary)
        { (raisePlan q P.base.data.plan R).working with ordinaryDomainRequirements := [] } := by
      rw [← P.joint_core]
      exact hraisedFit
    have hbfit := base_fit P.base.core P.original hjoint
    let orig := sources.original sources.base_index
    let Sreq := raiseRequestJetOrder R q
    have hd := working_sigma _ _ sources.base_core_data Sreq
    have hpOrig := working_heq _ _ orig.packet.data.plan
      (orig.dispersal.restrictPlan orig.trace.shrink)
      orig.trace.core orig.trace.plan Sreq
    rw [orig.dispersal.restrictPlan_working] at hpOrig
    have hworking : (raisePlan q P.base.data.plan R).working =
        (orig.dispersal.plan (X.extension.fitChartRequest Sreq)).working :=
      hd.symm.trans hpOrig
    have hc : orig.packet.core = P.base.core :=
      (Sigma.mk.inj_iff.mp sources.base_core_data).1
    rw [hworking, ← hc, orig.trace.core] at hbfit
    have hfitOrig : OrdinaryRoomFits orig.dispersal.core
        (PacketRequest.empty (X.extension.fitChartRequest Sreq).ordinary)
        { (orig.dispersal.plan (X.extension.fitChartRequest Sreq)).working with
          ordinaryDomainRequirements := [] } := by
      change OrdinaryRoomFits orig.dispersal.core
        (PacketRequest.empty (X.extension.fitChartRequest R).ordinary) _
      rw [hchartEq]
      exact hbfit
    have hU : (X.extension.fitChartRequest Sreq).ordinary.larger ⊆ fixed.room sources.base_index :=
      fun z hz => fixed.chart_inside sources.base_index (X.extension.fitChartRoom_larger _ hz).1
    have hbaseRoom : (raisePlan q P.base.data.plan R).working.ordinary = R.ordinary := by
      rw [hworking, frameConcreteFittedPlan_keeps (fixed.fixed sources.base_index)
        orig.trace.shrink Sreq hU hfitOrig]
      exact hchartEq
    have hkeepFit : OrdinaryRoomFits (jointFrameCore P.base.core P.original)
        (PacketRequest.empty (raisePlan q P.base.data.plan R).working.ordinary)
        { (raisePlan q P.base.data.plan R).working with ordinaryDomainRequirements := [] } := by
      rw [hbaseRoom]
      exact hjoint
    have hsub : (raisePlan q P.base.data.plan R).working.ordinary.larger ⊆ B := by
      rw [hbaseRoom]
      exact hBfit
    change (X.packet.data.plan R).working.ordinary = _
    rw [hw R]
    exact (hkeep R hsub hkeepFit).trans hbaseRoom

end Hilbert16.FramePolynomial.NativeFiniteRooms
