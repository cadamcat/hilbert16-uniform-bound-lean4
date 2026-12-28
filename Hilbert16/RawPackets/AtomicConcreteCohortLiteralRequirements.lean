import Hilbert16.Blueprint.Controls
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
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OrdinaryPacketPackages.Pending.ConcreteChartPlanItems
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanItems
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicConcreteCohortLiteralFrameLibrary
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameConcretePlanSources
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.JointFrameCore
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Transfers
import Hilbert16.RawPackets.Pending.JointFramePlannedSeeds
/-! # Ordinary requirements of literal cohort preparations -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.OneRateLayers
  Hilbert16.OrdinaryPacketPackages Hilbert16.RawPacketCovers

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

private theorem workingOfCoreDataEq
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (D₀ D₁ : Σ C : PacketCore (FlagLift F) F n b, PacketData C)
    (h : D₀ = D₁) (R : PacketRequest m n k b) :
    (D₀.2.plan R).working = (D₁.2.plan R).working := by
  cases h
  rfl

private theorem requirementsOfDataHEq
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C₀ C₁ : PacketCore (FlagLift F) F n b)
    (D₀ : PacketData C₀) (D₁ : PacketData C₁)
    (hc : C₀ = C₁) (hd : HEq D₀ D₁) (R : PacketRequest m n k b) :
    (D₀.plan R).working.ordinaryDomainRequirements =
      (D₁.plan R).working.ordinaryDomainRequirements := by
  subst C₁
  cases hd
  rfl

variable {a n m extra : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
  {H : AtomicFrameChart A} {X : AtomicFrameContext H} {P : AtomicFrameCohort X}

/-- The actual joint context plan keeps the explicit requirement list of
every input, before choosing any family or subsequent ordinary room.
Source: 03-separation.tex:91–112; 04-calculus.tex:34–77,95–127. -/
theorem AtomicFrameCohortConcretePlanSources.contextPlan_requirements
    (sources : AtomicFrameCohortConcretePlanSources P)
    (R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point) :
    (X.packet.data.plan R).working.ordinaryDomainRequirements = R.ordinaryDomainRequirements := by
  classical
  letI := P.finite
  letI := Fintype.ofFinite P.Index
  obtain ⟨q, rooms, side, hs, hl, hp, _⟩ := P.plan_provenance
  have hw := workingOfPlanHEq _ _ X.packet.data.plan
    (fun R => roomPlan P.base.core P.original R (raisePlan q P.base.data.plan R)
      (rooms R) (hs R) (hl R) (side R)) P.joint_core hp R
  have hd := workingOfCoreDataEq _ _ sources.base_core_data (raiseRequestJetOrder R q)
  have hi := concreteChartPlan_initialSourceItems
    (sources.original sources.base_index).origin
    (sources.original sources.base_index).trace (raiseRequestJetOrder R q)
  rw [hw]
  change (P.base.data.plan (raiseRequestJetOrder R q)).working.ordinaryDomainRequirements = _
  rw [← hd, hi.2.2.2, buildInitialSourcePlan_requirements]
  rfl

/-- The same literal joining preparation of the original whole member data
adds no explicit ordinary requirement. Repetitions in the fold are allowed;
membership, rather than equality of the lists, is retained.
Source: 03-separation.tex:91–112; 04-calculus.tex:34–77,95–127. -/
theorem AtomicFrameCohortConcretePlanSources.literalPreparation_requirements
    (sources : AtomicFrameCohortConcretePlanSources P)
    (M : ∀ o : Option P.Index, ChartFrameMember X.extension X.packet.regular
      (Option.elim o (FrameAtom.context X.packet.core) P.member).core)
    (hnone : HEq (M none).data X.packet.data)
    (hsome : ∀ i : P.Index, HEq (M (some i)).data (sources.original i).packet.data)
    (l : List (Option P.Index))
    (prepare : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point →
      PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point)
    (hliteral : ∀ R, prepare R = l.foldr
      (fun o acc => Hilbert16.OwningSymbols.unionReq ((M o).data.plan R).working acc) R)
    (R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point)
    (U : Set (ComplexSpace H.ordinaryCount)) :
    U ∈ (prepare R).ordinaryDomainRequirements ↔ U ∈ R.ordinaryDomainRequirements := by
  have hm : ∀ o, ((M o).data.plan R).working.ordinaryDomainRequirements =
      R.ordinaryDomainRequirements := by
    intro o
    cases o with
    | none =>
      exact (requirementsOfDataHEq _ _ (M none).data X.packet.data rfl hnone R).trans
        (sources.contextPlan_requirements R)
    | some i =>
      have hc : (P.member i).core = (sources.original i).packet.core :=
        (P.member_core i).trans (sources.original_core i).symm
      exact (requirementsOfDataHEq _ _ (M (some i)).data
        (sources.original i).packet.data hc (hsome i) R).trans
        ((concreteChartPlan_initialSourceItems (sources.original i).origin
          (sources.original i).trace R).2.2.2.trans
          (buildInitialSourcePlan_requirements _ R))
  rw [hliteral R]
  clear hliteral
  induction l with
  | nil => rfl
  | cons o l ih =>
    change U ∈ ((M o).data.plan R).working.ordinaryDomainRequirements ++
      (l.foldr (fun o acc => Hilbert16.OwningSymbols.unionReq
        ((M o).data.plan R).working acc) R).ordinaryDomainRequirements ↔ _
    constructor
    · intro hU
      rcases List.mem_append.mp hU with hU | hU
      · rwa [hm o] at hU
      · exact ih.mp hU
    · intro hU
      exact List.mem_append_right _ (ih.mpr hU)

end Hilbert16.RawPackets
