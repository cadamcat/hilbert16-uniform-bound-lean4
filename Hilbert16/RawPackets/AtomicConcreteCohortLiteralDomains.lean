import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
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
import Hilbert16.FramePolynomial.Pending.ContextBaseGuardNewItemFit
import Hilbert16.FramePolynomial.Pending.CrossCoreSourceDomains
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OrdinaryPacketPackages.Pending.ConcreteChartPlanItems
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicConcreteCohortLiteralRequirements
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameConcretePlanSources
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.JointFrameCore
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Transfers
import Hilbert16.RawPackets.Pending.JointFramePlannedSeeds
/-! # Cross-tree domains of a literal finite cohort preparation -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
  Hilbert16.OrdinaryPacketPackages Hilbert16.FramePolynomial Hilbert16.RawPacketCovers

private theorem workingOfPlanHEq
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C₀ C₁ : PacketCore (FlagLift F) F n b)
    (P₀ : ∀ R : PacketRequest m n k b, PlannedPacketRequest C₀ R)
    (P₁ : ∀ R : PacketRequest m n k b, PlannedPacketRequest C₁ R)
    (hc : C₀ = C₁) (hp : HEq P₀ P₁) (R : PacketRequest m n k b) :
    (P₀ R).working = (P₁ R).working := by
  subst C₁
  cases hp
  rfl

private theorem itemsOfDataHEq
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C₀ C₁ : PacketCore (FlagLift F) F n b) (D₀ : PacketData C₀) (D₁ : PacketData C₁)
    (hc : C₀ = C₁) (hd : HEq D₀ D₁) (R : PacketRequest m n k b) :
    (D₀.plan R).working.labels = (D₁.plan R).working.labels ∧
    (D₀.plan R).working.domainUses = (D₁.plan R).working.domainUses ∧
    (D₀.plan R).working.transitions = (D₁.plan R).working.transitions := by
  subst C₁
  cases hd
  exact ⟨rfl, rfl, rfl⟩

private theorem itemsOfCoreDataEq
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (D₀ D₁ : Σ C : PacketCore (FlagLift F) F n b, PacketData C) (h : D₀ = D₁)
    (R : PacketRequest m n k b) :
    (D₀.2.plan R).working.labels = (D₁.2.plan R).working.labels ∧
    (D₀.2.plan R).working.domainUses = (D₁.2.plan R).working.domainUses ∧
    (D₀.2.plan R).working.transitions = (D₁.2.plan R).working.transitions := by
  cases h
  exact ⟨rfl, rfl, rfl⟩

variable {a n m extra : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
  {H : AtomicFrameChart A} {X : AtomicFrameContext H} {P : AtomicFrameCohort X}

/-- Every actual member of the literal preparation keeps the initial source
items of its own native core. The context uses the original base tree; each
other member uses its own tree. Whole data identities supply these facts.
Source: 04-calculus.tex:95–127; 11-counting.tex:838–871. -/
theorem AtomicFrameCohortConcretePlanSources.literalMember_initialItems
    (sources : AtomicFrameCohortConcretePlanSources P)
    (M : ∀ o : Option P.Index, ChartFrameMember X.extension X.packet.regular
      (Option.elim o (FrameAtom.context X.packet.core) P.member).core)
    (hnone : HEq (M none).data X.packet.data)
    (hsome : ∀ i : P.Index, HEq (M (some i)).data (sources.original i).packet.data)
    (o : Option P.Index) (R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point) :
    ((M o).data.plan R).working.labels =
      (buildInitialSourcePlan (Option.elim o P.base.core P.original) R).working.labels ∧
    ((M o).data.plan R).working.domainUses =
      (buildInitialSourcePlan (Option.elim o P.base.core P.original) R).working.domainUses ∧
    ((M o).data.plan R).working.transitions =
      (buildInitialSourcePlan (Option.elim o P.base.core P.original) R).working.transitions := by
  classical
  cases o with
  | none =>
    letI := P.finite
    letI := Fintype.ofFinite P.Index
    have hm := itemsOfDataHEq _ _ (M none).data X.packet.data rfl hnone R
    obtain ⟨q, rooms, side, hs, hl, hp, _⟩ := P.plan_provenance
    have hw := workingOfPlanHEq _ _ X.packet.data.plan
      (fun R => roomPlan P.base.core P.original R (raisePlan q P.base.data.plan R)
        (rooms R) (hs R) (hl R) (side R)) P.joint_core hp R
    have hb := itemsOfCoreDataEq _ _ sources.base_core_data (raiseRequestJetOrder R q)
    have hi := concreteChartPlan_initialSourceItems
      (sources.original sources.base_index).origin
      (sources.original sources.base_index).trace (raiseRequestJetOrder R q)
    have hc : (sources.original sources.base_index).packet.core = P.base.core :=
      (Sigma.mk.inj_iff.mp sources.base_core_data).1
    rw [hw] at hm
    refine ⟨hm.1.trans ?_, hm.2.1.trans ?_, hm.2.2.trans ?_⟩
    · change (P.base.data.plan (raiseRequestJetOrder R q)).working.labels = _
      exact (hb.1.symm.trans hi.1).trans (by rw [hc]; rfl)
    · change (P.base.data.plan (raiseRequestJetOrder R q)).working.domainUses = _
      exact (hb.2.1.symm.trans hi.2.1).trans (by rw [hc]; rfl)
    · change (P.base.data.plan (raiseRequestJetOrder R q)).working.transitions = _
      exact (hb.2.2.symm.trans hi.2.2.1).trans (by rw [hc]; rfl)
  | some i =>
    have hc : (P.member i).core = (sources.original i).packet.core :=
      (P.member_core i).trans (sources.original_core i).symm
    have hm := itemsOfDataHEq _ _ (M (some i)).data
      (sources.original i).packet.data hc (hsome i) R
    have hi := concreteChartPlan_initialSourceItems
      (sources.original i).origin (sources.original i).trace R
    refine ⟨?_, ?_, ?_⟩
    · exact (hm.1.trans hi.1).trans (by rw [sources.original_core i]; rfl)
    · exact (hm.2.1.trans hi.2.1).trans (by rw [sources.original_core i]; rfl)
    · exact (hm.2.2.trans hi.2.2.1).trans (by rw [sources.original_core i]; rfl)

/-- The same literal preparation has fixed pullback lists on the joint
context core for every native member's generated items. The payload may
contain any fixed domain lists; no native trees or coefficients are equated.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127; 11-counting.tex:838–871. -/
theorem AtomicFrameCohortConcretePlanSources.literalPreparation_crossCoreDomains
    (sources : AtomicFrameCohortConcretePlanSources P)
    (M : ∀ o : Option P.Index, ChartFrameMember X.extension X.packet.regular
      (Option.elim o (FrameAtom.context X.packet.core) P.member).core)
    (hnone : HEq (M none).data X.packet.data)
    (hsome : ∀ i : P.Index, HEq (M (some i)).data (sources.original i).packet.data)
    (l : List (Option P.Index))
    (prepare : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point →
      PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point)
    (hliteral : ∀ R, prepare R = l.foldr
      (fun o acc => OwningSymbols.unionReq ((M o).data.plan R).working acc) R)
    (Y : ItemDomainLists H.scaleCount H.ordinaryCount H.point) :
    ∃ Z : ItemDomainLists H.scaleCount H.ordinaryCount H.point,
      ∀ (K L : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point)
        (U : Set (ComplexSpace H.ordinaryCount)),
        PacketRequest.NewBaseItemDomain X.packet.core Y (prepare K) (prepare L) U →
        PacketRequest.NewBaseItemDomain X.packet.core Z K L U := by
  obtain ⟨Z, hZ⟩ := literalSourcePlans_crossCoreDomains_exists X.packet.core
    (fun o => Option.elim o P.base.core P.original)
    (fun o R => ((M o).data.plan R).working)
    (sources.literalMember_initialItems M hnone hsome) l Y
  refine ⟨Z, ?_⟩
  intro K L U hU
  apply hZ K L U
  rw [← hliteral K, ← hliteral L]
  exact hU

end Hilbert16.RawPackets
