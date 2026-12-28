import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ChartFrameLibraryEstimates
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.FramePolynomial.Pending.CrossCoreSourceDomains
import Hilbert16.FramePolynomial.Pending.NativeFiniteMonomialLibraryEndpointRooms.FitTools
import Hilbert16.FramePolynomial.Pending.NativeFiniteMonomialLibraryEndpointRooms.NativeContext
import Hilbert16.FramePolynomial.Pending.NativeFiniteMonomialLibraryEndpointRooms.NativeMembers
import Hilbert16.FramePolynomial.Pending.NativeFiniteMonomialLibraryEndpointRooms.RoomRetention
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Plan
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicConcreteCohortLiteralDomains
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameConcretePlanFixedRooms
import Hilbert16.RawPackets.AtomicFrameConcretePlanSources
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.JointFrameCore
import Hilbert16.RawPackets.JointFramePlanRoomProvenance
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Transfers
import Hilbert16.RawPackets.Pending.JointFramePlannedSeeds
/-! # Retention by literal native preparations

Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–158.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace Hilbert16.FramePolynomial.NativeFiniteRooms
open Set Hilbert16.Blueprint Hilbert16.RawPackets Hilbert16.RawPacketCovers
  Hilbert16.OneRateLayers Hilbert16.OrdinaryPacketPackages

variable {a n m extra : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
  {H : AtomicFrameChart A} {X : AtomicFrameContext H} {P : AtomicFrameCohort X}

private theorem context_chart
    (sources : AtomicFrameCohortConcretePlanSources P)
    (R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point) :
    (X.packet.data.plan R).working.ordinary.larger ⊆ X.extension.chartRoomSet := by
  classical
  letI := P.finite
  letI := Fintype.ofFinite P.Index
  obtain ⟨q, rooms, side, hs, hl, hp, _⟩ := P.plan_provenance
  have working : ∀ (C₀ C₁ : PacketCore (FlagLift H.signature) H.signature
        H.ordinaryCount H.point)
      (P₀ : ∀ R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
        PlannedPacketRequest C₀ R)
      (P₁ : ∀ R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
        PlannedPacketRequest C₁ R),
      C₀ = C₁ → HEq P₀ P₁ → ∀ R, (P₀ R).working = (P₁ R).working := by
    intro C₀ C₁ P₀ P₁ hc hp
    subst C₁
    cases hp
    intro R
    rfl
  have hw := working _ _ X.packet.data.plan
    (fun R => roomPlan P.base.core P.original R (raisePlan q P.base.data.plan R)
      (rooms R) (hs R) (hl R) (side R)) P.joint_core hp R
  let orig := sources.original sources.base_index
  let Sreq := raiseRequestJetOrder R q
  have hd : (orig.packet.data.plan Sreq).working = (P.base.data.plan Sreq).working := by
    have project : ∀ (D₀ D₁ : Σ C : PacketCore (FlagLift H.signature) H.signature
        H.ordinaryCount H.point, PacketData C), D₀ = D₁ →
        (D₀.2.plan Sreq).working = (D₁.2.plan Sreq).working := by
      intro D₀ D₁ h
      cases h
      rfl
    exact project _ _ sources.base_core_data
  have ho := working _ _ orig.packet.data.plan
    (orig.dispersal.restrictPlan orig.trace.shrink) orig.trace.core orig.trace.plan Sreq
  rw [orig.dispersal.restrictPlan_working] at ho
  rw [hw]
  change (rooms R).larger ⊆ X.extension.chartRoomSet
  apply (hl R).trans
  change (P.base.data.plan Sreq).working.ordinary.larger ⊆ _
  rw [← hd, ho]
  exact (orig.dispersal.plan (X.extension.fitChartRequest Sreq)).refines.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
    (X.extension.fitChartRoom_larger _)

/-- Same-plan own-room fits suffice for native room retention after fixed
new-item guards. Each use remains on the original literal preparation. -/
theorem native_keepsRooms
    (sources : AtomicFrameCohortConcretePlanSources P)
    (fixed : AtomicFrameCohortConcretePlanFixedRooms sources)
    (hprov : letI := P.finite; JointFramePlanRoomProvenance P.base P.original X.packet)
    (hown : ∀ R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
      OrdinaryRoomFits X.packet.core
        (PacketRequest.empty (X.packet.data.plan R).working.ordinary)
        { (X.packet.data.plan R).working with ordinaryDomainRequirements := [] })
    (M : ∀ o : Option P.Index, ChartFrameMember X.extension X.packet.regular
      (Option.elim o (FrameAtom.context X.packet.core) P.member).core)
    (hnone : HEq (M none).data X.packet.data)
    (hsome : ∀ i : P.Index, HEq (M (some i)).data (sources.original i).packet.data)
    (l : List (Option P.Index))
    (prepare : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point →
      PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point)
    (hliteral : ∀ R, prepare R = l.foldr
      (fun o acc => OwningSymbols.unionReq ((M o).data.plan R).working acc) R)
    (hprepare : ∀ o R, ((M o).data.plan R).working.Refines (prepare R)) :
    KeepsRooms X.packet.core prepare := by
  obtain ⟨Y, hY⟩ := initialSourcePlan_crossCoreDomains_exists
    P.base.core X.packet.core ItemDomainLists.empty
  obtain ⟨B, hB, hkeep⟩ := nativeContext_keeps sources fixed hprov
  have hd : (M none).data = X.packet.data := eq_of_heq hnone
  have hitems (R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point) :=
    sources.literalMember_initialItems M hnone hsome none R
  simp only [hd] at hitems
  refine ⟨Y, ?_⟩
  intro K L hs hl hpay
  have hplanL : L.ordinary.larger ⊆ (X.packet.data.plan K).working.ordinary.larger := by
    have h := (hprepare none K).2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hd] at h
    exact hl.trans h
  have hfit := clearedFit_of_own X.packet.core
    (X.packet.data.plan K).working (X.packet.data.plan L).working L.ordinary
    hplanL (hown K) (by
      intro U hU
      apply hpay U
      apply hY K L U
      simpa only [PacketRequest.NewBaseItemDomain, Option.elim_none,
        (hitems K).1, (hitems K).2.1, (hitems K).2.2,
        (hitems L).1, (hitems L).2.1, (hitems L).2.2] using hU)
  have hchart := hplanL.trans (context_chart sources K)
  have hcontext := hkeep L hchart (hplanL.trans (hB K)) hfit
  have hmembers : ∀ o : Option P.Index,
      ((M o).data.plan L).working.ordinary = L.ordinary := by
    intro o
    cases o with
    | none => rw [hd]; exact hcontext
    | some i =>
      have hc : (P.member i).core = (sources.original i).packet.core :=
        (P.member_core i).trans (sources.original_core i).symm
      have heq : ((M (some i)).data.plan L).working.ordinary =
          ((sources.original i).packet.data.plan L).working.ordinary := by
        have project : ∀ (C₀ C₁ : PacketCore (FlagLift H.signature) H.signature
            H.ordinaryCount H.point) (D₀ : PacketData C₀) (D₁ : PacketData C₁),
            C₀ = C₁ → HEq D₀ D₁ → (D₀.plan L).working.ordinary =
              (D₁.plan L).working.ordinary := by
          intro C₀ C₁ D₀ D₁ hc hd
          subst C₁
          cases hd
          rfl
        exact project _ _ (M (some i)).data (sources.original i).packet.data hc (hsome i)
      exact heq.trans (nativeMember_keeps sources fixed L hchart hfit i)
  have hfold : ∀ l₀ : List (Option P.Index),
      L.ordinary.smaller ⊆ (l₀.foldr
        (fun o acc => OwningSymbols.unionReq ((M o).data.plan L).working acc) L).ordinary.smaller ∧
      L.ordinary.larger ⊆ (l₀.foldr
        (fun o acc => OwningSymbols.unionReq ((M o).data.plan L).working acc) L).ordinary.larger := by
    intro l₀
    induction l₀ with
    | nil => exact ⟨Subset.rfl, Subset.rfl⟩
    | cons o l₀ ih =>
        exact ⟨fun z hz => ⟨by simpa only [hmembers o] using hz, ih.1 hz⟩,
          fun z hz => ⟨by simpa only [hmembers o] using hz, ih.2 hz⟩⟩
  rw [hliteral L]
  exact hfold l

end Hilbert16.FramePolynomial.NativeFiniteRooms
