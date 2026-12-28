import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.SourcePlanKeepsHeld
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketBounds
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
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.Pending.ContextSourceCutDomains
import Hilbert16.FramePolynomial.Pending.NativeFiniteMonomialLibraryEndpointRooms.NativeContext
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Plan
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.OrdinaryPacketPackages.Pending.ConcreteChartPlanItems
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanItems
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanUseCases
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicConcreteCohortLiteralFrameLibrary
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameConcretePlanFixedRooms
import Hilbert16.RawPackets.AtomicFrameConcretePlanSources
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.JointFrameCore
import Hilbert16.RawPackets.JointFrameLists
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Transfers
import Hilbert16.RawPackets.Pending.JointFramePlannedSeeds
import Hilbert16.RawPackets.Pending.SourcePlanNewTerminalDomain
import Hilbert16.Retest.FormalArray
/-! # Complete fitted rooms of the native members

Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–158.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace Hilbert16.FramePolynomial.NativeFiniteRooms
open Set Hilbert16.Blueprint Hilbert16.RawPackets Hilbert16.RawPacketCovers
  Hilbert16.OneRateLayers Hilbert16.OrdinaryPacketPackages
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- The source plan of an empty request has no terminal use but the fixed zeros of the backgrounds. -/
private theorem emptyCompletion_terminalUse_fixed (C : PacketCore Tag F n b)
    (O : OrdinaryRoom n b) (u : PacketDomainUse m)
    (hu : u ∈ (buildInitialSourcePlan C (PacketRequest.empty O)).working.domainUses)
    (hterm : u.label.1 = Fin.last m) : u ∈ fixedZeroTerminalBackgroundUses C := by
  rcases terminalSourceUse_cases C _ hu hterm with asked | fixed | ⟨t, ht, _⟩ | ⟨t, ht, _⟩
  · exact (List.not_mem_nil asked).elim
  · exact fixed
  · exact (List.not_mem_nil ht).elim
  · exact (List.not_mem_nil ht).elim

private theorem emptyCompletion_label_nonterminal (C : PacketCore Tag F n b)
    (O : OrdinaryRoom n b) (sg : Bool) (α : PacketLabel m)
    (hα : α.1 = Fin.last m) :
    (sg, α) ∉ (buildInitialSourcePlan C (PacketRequest.empty O)).working.labels := fun hmem =>
  Finset.notMem_empty _ ((buildInitialSourcePlan_terminalLabel_iff C (PacketRequest.empty O) hα).mp hmem)

private theorem baseDomain_in_jointLists {β : Type} [Fintype β]
    (C : PacketCore Tag F n b) (M : β → PacketCore Tag F n b) (i : β)
    (R : PacketRequest m n k b) {U : Set (ComplexSpace n)}
    (hU : PacketRequest.NewBaseItemDomain (M i) ItemDomainLists.empty
      (PacketRequest.empty R.ordinary) R U) :
    U ∈ frameContextSourceDomains (jointFrameCore C M) R := by
  have hi : i ∈ (Finset.univ : Finset β).toList := Finset.mem_toList.mpr (Finset.mem_univ i)
  simp only [frameContextSourceDomains, List.mem_append, List.mem_flatMap]
  rcases hU with ⟨t, ht, _, hU⟩ | ⟨x, hx, _, hU⟩ | ⟨u, hu, _, hU⟩
  · refine Or.inl (Or.inl ⟨t, ht, ?_⟩)
    change U ∈ C.transitionDomains t ++ (Finset.univ : Finset β).toList.flatMap _
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, hi, List.mem_append_right _ hU⟩)
  · refine Or.inl (Or.inr ⟨x, Finset.mem_toList.mpr hx, ?_⟩)
    change U ∈ C.labelDomains x ++ (Finset.univ : Finset β).toList.flatMap _
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, hi, hU⟩)
  · refine Or.inr ⟨u, hu, ?_⟩
    change U ∈ C.useDomains u ++ (Finset.univ : Finset β).toList.flatMap _
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, hi, hU⟩)

/- A terminal coefficient which the source plan of `R` reads is new beyond the source plan of the
empty request, or it is read at a fixed zero of a background, which every source plan lists. -/
private theorem initial_new_terminal_from_empty
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (R : PacketRequest m n k b)
    (O : OrdinaryRoom n b) (sg : Bool) (α : PacketLabel m)
    (hα : α.1 = Fin.last m)
    (hnew : PacketRequest.NewLabel C (PacketRequest.empty O)
      (buildInitialSourcePlan C R).working sg α) :
    PacketRequest.NewLabel C
      (buildInitialSourcePlan C (PacketRequest.empty O)).working
      (buildInitialSourcePlan C R).working sg α ∨
    ∃ u ∈ fixedZeroTerminalBackgroundUses C, u.sign = sg ∧ u.label = α := by
  rcases hnew with ⟨hl, _⟩ | ⟨u, hu, _, hsg, hl⟩ | ⟨t, ht, _, a, ha, hc⟩
  · exact Or.inl (Or.inl ⟨hl, emptyCompletion_label_nonterminal C O sg α hα⟩)
  · by_cases hu0 : u ∈ (buildInitialSourcePlan C (PacketRequest.empty O)).working.domainUses
    · exact Or.inr ⟨u, emptyCompletion_terminalUse_fixed C O u hu0
        ((congrArg (fun x : PacketLabel m => x.1) hl).trans hα), hsg, hl⟩
    · exact Or.inl (Or.inr (Or.inl ⟨u, hu, hu0, hsg, hl⟩))
  · refine Or.inl (Or.inr (Or.inr ⟨t, ht, ?_, a, ha, hc⟩))
    simp only [buildInitialSourcePlan_transitions, PacketRequest.empty, List.not_mem_nil,
      not_false_eq_true]

private theorem useDomain_in_joint {β : Type} [Fintype β]
    (C : PacketCore Tag F n b) (M : β → PacketCore Tag F n b) (i : β)
    (u : PacketDomainUse m) (hα : u.label.1 = Fin.last m) :
    ((M i).coefficient u.sign (u.label.terminalExponent hα)).domain ∈
      (jointFrameCore C M).useDomains u := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), ?_⟩)
  unfold ItemDomainLists.baseUse PacketRequest.labelTerminalDomains
  rw [dite_eq_left hα]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _))

private theorem listed_fit (C : PacketCore Tag F n b)
    (R W : PacketRequest m n k b) (hRW : R.Refines W)
    (hfit : OrdinaryRoomFits C (PacketRequest.empty R.ordinary)
      { W with ordinaryDomainRequirements := [] })
    (U : Set (ComplexSpace n)) (hU : U ∈ frameContextSourceDomains C R) :
    closure R.ordinary.larger ⊆ U := by
  apply hfit.2.2 U
  rcases List.mem_append.mp hU with hU | hU
  · rcases List.mem_append.mp hU with hU | hU
    · obtain ⟨t, ht, hU⟩ := List.mem_flatMap.mp hU
      exact Or.inl ⟨t, hRW.2.2.2.2.2.2.1 t ht, List.not_mem_nil, hU⟩
    · obtain ⟨x, hx, hU⟩ := List.mem_flatMap.mp hU
      exact Or.inr (Or.inl ⟨x, hRW.1 (Finset.mem_toList.mp hx),
        by simp [PacketRequest.empty], hU⟩)
  · obtain ⟨u, hu, hU⟩ := List.mem_flatMap.mp hU
    exact Or.inr (Or.inr ⟨u, hRW.2.2.2.1 u hu, List.not_mem_nil, hU⟩)

/-- A fit of the joint core on the empty request pays each terminal coefficient which the source
plan of a member reads. The fixed zeros of the backgrounds belong to every plan; the joint core
lists the coefficient domain of each member for them.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–158. -/
theorem jointFit_memberTerminal {β : Type} [Fintype β]
    (C : PacketCore Tag F n b) (M : β → PacketCore Tag F n b) (i : β)
    (R W : PacketRequest m n k b) (hRW : R.Refines W)
    (zeros : ListsFixedZeros (jointFrameCore C M) W)
    (hfit : OrdinaryRoomFits (jointFrameCore C M) (PacketRequest.empty R.ordinary)
      { W with ordinaryDomainRequirements := [] })
    (sg : Bool) (α : PacketLabel m) (hα : α.1 = Fin.last m)
    (hnew : PacketRequest.NewLabel (M i) (PacketRequest.empty R.ordinary)
      (buildInitialSourcePlan (M i) R).working sg α) :
    closure R.ordinary.larger ⊆ ((M i).coefficient sg (α.terminalExponent hα)).domain := by
  rcases initial_new_terminal_from_empty (M i) R R.ordinary sg α hα hnew with later | ⟨u, fixed, rfl, rfl⟩
  · exact listed_fit (jointFrameCore C M) R W hRW hfit _ (baseDomain_in_jointLists C M i R
      (sourcePlan_newTerminalDomain (M i) (PacketRequest.empty R.ordinary) R sg α hα later))
  · have band : (M i).firstBand = (jointFrameCore C M).firstBand :=
      Fin.ext ((M i).firstBand_zero.trans (jointFrameCore C M).firstBand_zero.symm)
    have used : u ∈ W.domainUses := zeros.2 u (List.mem_append_right _ (by
      simpa only [fixedZeroTerminalBackgroundUses, band] using fixed))
    exact hfit.2.2 _ (Or.inr (Or.inr ⟨u, used, List.not_mem_nil, useDomain_in_joint C M i u hα⟩))

variable {a n m extra : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
  {H : AtomicFrameChart A} {X : AtomicFrameContext H} {P : AtomicFrameCohort X}

/- The plan of the joint context has the labels and uses of a source plan of the base core, so it
lists the fixed zeros. -/
private theorem contextPlan_listsFixedZeros
    (sources : AtomicFrameCohortConcretePlanSources P)
    (R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point) :
    ListsFixedZeros X.packet.core (X.packet.data.plan R).working := by
  classical
  letI := P.finite
  letI := Fintype.ofFinite P.Index
  have project : ∀ (C₀ C₁ : PacketCore (FlagLift H.signature) H.signature
        H.ordinaryCount H.point)
      (P₀ : ∀ R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
        PlannedPacketRequest C₀ R)
      (P₁ : ∀ R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
        PlannedPacketRequest C₁ R),
      C₀ = C₁ → HEq P₀ P₁ → (P₀ R).working = (P₁ R).working := by
    intro C₀ C₁ P₀ P₁ hc hp
    subst C₁
    cases hp
    rfl
  have projectData : ∀ D₀ D₁ : Σ C : PacketCore (FlagLift H.signature) H.signature
        H.ordinaryCount H.point, PacketData C, D₀ = D₁ →
      ∀ S, (D₀.2.plan S).working = (D₁.2.plan S).working := by
    rintro D₀ _ rfl S
    rfl
  obtain ⟨q, rooms, side, hs, hl, hp, _⟩ := P.plan_provenance
  have hw := project _ _ X.packet.data.plan
    (fun R => roomPlan P.base.core P.original R (raisePlan q P.base.data.plan R)
      (rooms R) (hs R) (hl R) (side R)) P.joint_core hp
  let Q := (sources.original sources.base_index).packet
  let S := raiseRequestJetOrder R q
  have hb : (Q.data.plan S).working = (P.base.data.plan S).working :=
    projectData _ _ sources.base_core_data S
  have hi := concreteChartPlan_initialSourceItems
    (sources.original sources.base_index).origin
    (sources.original sources.base_index).trace S
  have zeros := (listsFixedZeros_buildInitialSourcePlan Q.core S).of_core X.packet.core
  rw [hw]
  change ListsFixedZeros X.packet.core
    (reroom (P.base.data.plan S).working (rooms R) (side R))
  rw [← hb]
  exact ⟨hi.1.symm ▸ zeros.1, hi.2.1.symm ▸ zeros.2⟩

/-- A cleared fit of the joint context pays the full initial completion
of every original member on the same fitted input room. -/
theorem nativeMember_fits
    (sources : AtomicFrameCohortConcretePlanSources P)
    (R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point)
    (hfit : OrdinaryRoomFits X.packet.core (PacketRequest.empty R.ordinary)
      { (X.packet.data.plan R).working with ordinaryDomainRequirements := [] })
    (i : P.Index) :
    OrdinaryRoomFits (sources.original i).packet.core (PacketRequest.empty R.ordinary)
      { ((sources.original i).packet.data.plan R).working with ordinaryDomainRequirements := [] } := by
  classical
  letI := P.finite
  letI := Fintype.ofFinite P.Index
  let Q := (sources.original i).packet
  have hitems := concreteChartPlan_initialSourceItems
    (sources.original i).origin (sources.original i).trace R
  refine ⟨?_, ?_, ?_⟩
  · intro sg α hα hnew
    have hinit : PacketRequest.NewLabel Q.core (PacketRequest.empty R.ordinary)
        (buildInitialSourcePlan Q.core R).working sg α := by
      simpa only [PacketRequest.NewLabel, hitems.1, hitems.2.1, hitems.2.2.1] using hnew
    have paid : ∀ C : PacketCore (FlagLift H.signature) H.signature H.ordinaryCount H.point,
        C = P.original i →
        PacketRequest.NewLabel C (PacketRequest.empty R.ordinary) (buildInitialSourcePlan C R).working sg α →
        closure R.ordinary.larger ⊆ (C.coefficient sg (α.terminalExponent hα)).domain := by
      rintro _ rfl new
      have zeros := contextPlan_listsFixedZeros sources R
      have refines := (X.packet.data.plan R).refines
      generalize (X.packet.data.plan R).working = W at zeros refines hfit
      rw [P.joint_core] at zeros hfit
      exact jointFit_memberTerminal P.base.core P.original i R W refines zeros hfit sg α hα new
    exact paid Q.core (sources.original_core i) hinit
  · intro U hU _
    exact False.elim (List.not_mem_nil hU)
  · intro U hU
    rcases hU with ⟨t, _, _, hU⟩ | ⟨x, _, _, hU⟩ | ⟨u, _, _, hU⟩
    all_goals
      rw [(sources.original i).trace.core] at hU
      exact False.elim (List.not_mem_nil hU)

/-- The original member keeps the same input room once the joint complete
fit is available there; the chart and fixed rooms remain unchanged. -/
theorem nativeMember_keeps
    (sources : AtomicFrameCohortConcretePlanSources P)
    (fixed : AtomicFrameCohortConcretePlanFixedRooms sources)
    (R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point)
    (hchart : R.ordinary.larger ⊆ X.extension.chartRoomSet)
    (hfit : OrdinaryRoomFits X.packet.core (PacketRequest.empty R.ordinary)
      { (X.packet.data.plan R).working with ordinaryDomainRequirements := [] })
    (i : P.Index) :
    ((sources.original i).packet.data.plan R).working.ordinary = R.ordinary := by
  have hfitQ := nativeMember_fits sources R hfit i
  let orig := sources.original i
  have project : ∀ (C₀ C₁ : PacketCore (FlagLift H.signature) H.signature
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
  have hw := project _ _ orig.packet.data.plan
    (orig.dispersal.restrictPlan orig.trace.shrink) orig.trace.core orig.trace.plan R
  rw [orig.dispersal.restrictPlan_working] at hw
  have hchartEq : (X.extension.fitChartRequest R).ordinary = R.ordinary :=
    X.extension.fitChartRoom_of_subset hchart
  have hfits : OrdinaryRoomFits orig.dispersal.core
      (PacketRequest.empty (X.extension.fitChartRequest R).ordinary)
      { (orig.dispersal.plan (X.extension.fitChartRequest R)).working with
        ordinaryDomainRequirements := [] } := by
    rw [hw, orig.trace.core] at hfitQ
    rw [hchartEq]
    exact hfitQ
  have hU : (X.extension.fitChartRequest R).ordinary.larger ⊆ fixed.room i :=
    fun z hz => fixed.chart_inside i (X.extension.fitChartRoom_larger _ hz).1
  exact (congrArg PacketRequest.ordinary hw).trans
    ((frameConcreteFittedPlan_keeps (fixed.fixed i) orig.trace.shrink R hU hfits).trans hchartEq)

end Hilbert16.FramePolynomial.NativeFiniteRooms
