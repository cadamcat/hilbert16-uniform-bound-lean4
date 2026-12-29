import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Pending.ChartFrameLibraryEstimates
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameConcretePlanSources
/-! # The words in the selected finite chart plans -/

noncomputable section

namespace Hilbert16.RawPackets

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OwningSymbols

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {D : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model D} {word : List (Fin a)} {array : PairedArray m n b}
  {E E' : FlagChartExtension D} {V : Set (Space k)}
  {X : ChartDispersal A word array E} {Q : ChartFramePacket A word E' V}

private theorem workingOfPlanEq
    {Tag : Type} {C C' : PacketCore Tag F n b} (core : C = C')
    {P : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {P' : ∀ R : PacketRequest m n k b, PlannedPacketRequest C' R}
    (plan : HEq P P') (R : PacketRequest m n k b) :
    (P R).working = (P' R).working := by
  subst C'
  cases plan
  rfl

/-- Each concrete construction preserves the derivative words through its
numerical plan and primitive identifications. -/
theorem concreteOrigin_plan_derivatives (origin : ConcreteChartDispersalOrigin X)
    (R : PacketRequest m n k b) : (X.plan R).working.derivatives = R.derivatives := by
  induction origin generalizing R with
  | layer => set_option maxHeartbeats 16000000 in rfl
  | stable => set_option maxHeartbeats 16000000 in rfl
  | weighted => set_option maxHeartbeats 16000000 in rfl
  | charge => set_option maxHeartbeats 16000000 in rfl
  | additive => set_option maxHeartbeats 16000000 in rfl
  | @primitiveIdentification K0 K1 model0 model1 A0 word0 array E X0 source
      A1 word1 agreement ih =>
      let data := X0.reidentifyPrimitiveData A1 word1 agreement
      exact (congrArg PacketRequest.derivatives (data.working R)).trans (ih R)

/-- A chart restriction preserves the words of the original request. -/
theorem concreteChartPlan_derivatives (origin : ConcreteChartDispersalOrigin X)
    (trace : ChartFrameCohortPlanTrace X Q) (R : PacketRequest m n k b) :
    (Q.data.plan R).working.derivatives = R.derivatives := by
  rw [workingOfPlanEq trace.core trace.plan R, X.restrictPlan_working trace.shrink R]
  exact concreteOrigin_plan_derivatives origin (E'.fitChartRequest R)

/-- A raised jet order and a change of room and side weight preserve the
words of the base plan. -/
theorem jointFramePlan_derivatives (Q₀ P : ChartFramePacket A word E' V)
    {I : Type} [Finite I] (members : I → PacketCore (FlagLift F) F n b)
    (core : letI := Fintype.ofFinite I; P.core = jointFrameCore Q₀.core members)
    (plan : JointFramePlanProvenance Q₀ members P)
    (base : ∀ R : PacketRequest m n k b, (Q₀.data.plan R).working.derivatives = R.derivatives)
    (R : PacketRequest m n k b) :
    (P.data.plan R).working.derivatives = R.derivatives := by
  let _ : Fintype I := Fintype.ofFinite I
  obtain ⟨q, rooms, side, small, large, stored, _⟩ := plan
  have work := workingOfPlanEq core stored R
  rw [work]
  exact base (raiseRequestJetOrder R q)

/-- Joining the member demands with a request preserves its words when
each member's plan preserves them. -/
theorem literalFramePreparation_derivatives
    {I : Type} (l : List I) (member : I → PacketRequest m n k b → PacketRequest m n k b)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (literal : ∀ R, prepare R = l.foldr (fun i acc => unionReq (member i R) acc) R)
    (memberWords : ∀ i R, (member i R).derivatives = R.derivatives) (R : PacketRequest m n k b) :
    (prepare R).derivatives = R.derivatives := by
  rw [literal]
  clear literal
  induction l with
  | nil => rfl
  | cons i l ih =>
    change (member i R).derivatives ∪
      (l.foldr (fun i acc => unionReq (member i R) acc) R).derivatives = R.derivatives
    rw [memberWords, ih, Finset.union_self]

private theorem workingOfDataEq
    {Tag : Type} {C C' : PacketCore Tag F n b} (core : C = C')
    {P : PacketData C} {P' : PacketData C'} (data : HEq P P')
    (R : PacketRequest m n k b) : (P.plan R).working = (P'.plan R).working := by
  subst C'
  cases data
  rfl

/-- The selected cohort's actual member data and its reroomed context
give the word sets in the literal joined preparation. -/
theorem replayedLiteralFramePreparation_derivatives
    {I : Type} [Finite I]
    {arity : I → ℕ} {kernel : ∀ i, ScalarKernel (arity i)}
    {model : ∀ i, PrimitiveCertificate (kernel i)}
    {input : ∀ i, PrimitiveFlagMap (model i) D} {word : ∀ i, List (Fin (arity i))}
    {array : I → PairedArray m n b} {original : I → FlagChartExtension D}
    {X : ∀ i, ChartDispersal (input i) (word i) (array i) (original i)}
    (Q : ∀ i, ChartFramePacket (input i) (word i) E V)
    (origin : ∀ i, ConcreteChartDispersalOrigin (X i))
    (trace : ∀ i, ChartFrameCohortPlanTrace (X i) (Q i)) (base : I)
    (P : ChartFramePacket (input base) (word base) E V)
    (core : letI := Fintype.ofFinite I; P.core = jointFrameCore (Q base).core fun i => (Q i).core)
    (plan : JointFramePlanProvenance (Q base) (fun i => (Q i).core) P)
    (Y : I → FrameAtom P.core) (members : ∀ i, (Y i).core = (Q i).core)
    (M : ∀ o : Option I, ChartFrameMember E P.regular
      (Option.elim o (FrameAtom.context P.core) Y).core)
    (contextData : HEq (M none).data P.data)
    (memberData : ∀ i, HEq (M (some i)).data (Q i).data)
    (order : List (Option I))
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (literal : ∀ R, prepare R = order.foldr
      (fun o acc => unionReq ((M o).data.plan R).working acc) R)
    (R : PacketRequest m n k b) :
    (prepare R).derivatives = R.derivatives := by
  apply literalFramePreparation_derivatives order (fun o R => ((M o).data.plan R).working) prepare literal
  intro o K
  cases o with
  | none =>
    rw [workingOfDataEq rfl contextData K]
    exact jointFramePlan_derivatives (Q base) P (fun i => (Q i).core) core plan
      (concreteChartPlan_derivatives (origin base) (trace base)) K
  | some i =>
    rw [workingOfDataEq (members i) (memberData i) K]
    exact concreteChartPlan_derivatives (origin i) (trace i) K

section Atomic

open Hilbert16.RawPacketCovers

variable {a n m extra : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
  {H : AtomicFrameChart A} {X : AtomicFrameContext H} {P : AtomicFrameCohort X}

local notation "Req" => PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point

theorem AtomicFrameCohortConcretePlanSources.literalPreparation_derivatives
    (sources : AtomicFrameCohortConcretePlanSources P)
    (M : ∀ o : Option P.Index, ChartFrameMember X.extension X.packet.regular
      (Option.elim o (FrameAtom.context X.packet.core) P.member).core)
    (hnone : HEq (M none).data X.packet.data)
    (hsome : ∀ i : P.Index, HEq (M (some i)).data (sources.original i).packet.data)
    (l : List (Option P.Index)) (prepare : Req → Req)
    (literal : ∀ R, prepare R = l.foldr
      (fun o acc => unionReq ((M o).data.plan R).working acc) R)
    (R : Req) :
    (prepare R).derivatives = R.derivatives := by
  letI := P.finite
  let baseSource := sources.original sources.base_index
  have baseWords (K : Req) : (P.base.data.plan K).working.derivatives = K.derivatives := by
    have same := congrArg (fun (item : Σ C : PacketCore (FlagLift H.signature) H.signature
        H.ordinaryCount H.point, PacketData C) => (item.2.plan K).working) sources.base_core_data
    rw [← same]
    exact concreteChartPlan_derivatives baseSource.origin baseSource.trace K
  apply literalFramePreparation_derivatives l (fun o K => ((M o).data.plan K).working) prepare literal
  intro o K
  cases o with
  | none =>
    rw [workingOfDataEq rfl hnone K]
    exact jointFramePlan_derivatives P.base X.packet P.original P.joint_core
      P.plan_provenance baseWords K
  | some i =>
    have core := (P.member_core i).trans (sources.original_core i).symm
    rw [workingOfDataEq core (hsome i) K]
    exact concreteChartPlan_derivatives (sources.original i).origin (sources.original i).trace K

end Atomic

end Hilbert16.RawPackets
