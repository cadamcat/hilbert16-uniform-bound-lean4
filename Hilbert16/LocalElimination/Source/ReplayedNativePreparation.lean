import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.SourcePlanKeepsHeld
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ChartFrameLibraryEstimates
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Realization
import Hilbert16.FramePolynomial.ConcreteFittedPlan
import Hilbert16.FramePolynomial.Pending.CrossCoreSourceDomains
import Hilbert16.FramePolynomial.Pending.NativeFiniteMonomialLibraryEndpointRooms.FitTools
import Hilbert16.FramePolynomial.Pending.NativeFiniteMonomialLibraryEndpointRooms.NativeMembers
import Hilbert16.FramePolynomial.Pending.NativeFiniteMonomialLibraryEndpointRooms.NativeRetention
import Hilbert16.FramePolynomial.Pending.NativeFiniteMonomialLibraryEndpointRooms.RoomRetention
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.LocalElimination.Source.ReplayedFrameLibrary
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Plan
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.OrdinaryPacketPackages.Pending.ConcreteChartPlanItems
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanItems
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RawPackets.ConcreteChartDispersalFixedRooms
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
import Hilbert16.RawPackets.JointFrameCore
import Hilbert16.RawPackets.JointFrameLists
import Hilbert16.RawPackets.JointFramePlanRoomProvenance
import Hilbert16.RawPackets.Pending.AtomicResidualPacketData.PreparationFits
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Transfers
import Hilbert16.RawPackets.Pending.JointFramePlannedSeeds
import Hilbert16.Retest.FormalArray
/-! # Room controls of the selected native replay preparation

The original primitive traces determine the joint context's fixed
source guards and its later fitted rooms, on the literal finite
preparation of this chart.
Source: `03-separation.tex:91–112`, `04-calculus.tex:95–127,1107–1129`. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers Hilbert16.RawPackets Hilbert16.OrdinaryPacketPackages
open Hilbert16.FramePolynomial Hilbert16.FramePolynomial.NativeFiniteRooms
  Hilbert16.RawPackets.AtomicResidualPacketData

private theorem replayedWorkingPlan_eq
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C C' : PacketCore Tag F n b} (core : C = C')
    {P : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {Q : ∀ R : PacketRequest m n k b, PlannedPacketRequest C' R}
    (plan : HEq P Q) (R : PacketRequest m n k b) :
    (P R).working = (Q R).working := by
  subst C'
  cases plan
  rfl

private theorem replayedWorkingData_eq
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C C' : PacketCore Tag F n b} (core : C = C')
    {P : PacketData C} {Q : PacketData C'} (data : HEq P Q)
    (R : PacketRequest m n k b) : (P.plan R).working = (Q.plan R).working := by
  subst C'
  cases data
  rfl

/-- The selected native plans give the initial item-domain pullbacks
and retain the explicit ordinary requirements across their literal join.
Source: `03-separation.tex:91–112`, `04-calculus.tex:95–127`. -/
theorem replayedNativePreparation_domains
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {E : FlagChartExtension D} {V : Set (Space k)}
    {I : Type} [Finite I]
    {arity : I → ℕ} {kernel : ∀ i, ScalarKernel (arity i)}
    {model : ∀ i, PrimitiveCertificate (kernel i)}
    {input : ∀ i, PrimitiveFlagMap (model i) D} {word : ∀ i, List (Fin (arity i))}
    {array : I → PairedArray m n b} {original : I → FlagChartExtension D}
    {X : ∀ i, ChartDispersal (input i) (word i) (array i) (original i)}
    (Q : ∀ i, ChartFramePacket (input i) (word i) E V)
    (origin : ∀ i, ConcreteChartDispersalOrigin (X i))
    (trace : ∀ i, ChartFrameCohortPlanTrace (X i) (Q i)) (base : I)
    (R : ChartFramePacket (input base) (word base) E V)
    (joint : letI := Fintype.ofFinite I; R.core = jointFrameCore (Q base).core fun i => (Q i).core)
    (plan : JointFramePlanProvenance (Q base) (fun i => (Q i).core) R)
    (Y : I → FrameAtom R.core) (members : ∀ i, (Y i).core = (Q i).core)
    (M : ∀ o : Option I, ChartFrameMember E R.regular
      (Option.elim o (FrameAtom.context R.core) Y).core)
    (contextData : HEq (M none).data R.data)
    (memberData : ∀ i, HEq (M (some i)).data (Q i).data)
    (order : List (Option I))
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (literal : ∀ K, prepare K = order.foldr
      (fun o acc => Hilbert16.OwningSymbols.unionReq ((M o).data.plan K).working acc) K) :
    (∀ K, (R.data.plan K).working.labels = (buildInitialSourcePlan (Q base).core K).working.labels ∧
      (R.data.plan K).working.domainUses = (buildInitialSourcePlan (Q base).core K).working.domainUses ∧
      (R.data.plan K).working.transitions = (buildInitialSourcePlan (Q base).core K).working.transitions) ∧
    PreparationDomainPullbacks R.core prepare ∧
      ∀ K U, U ∈ (prepare K).ordinaryDomainRequirements ↔ U ∈ K.ordinaryDomainRequirements := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let native : Option I → PacketCore (FlagLift F) F n b :=
    fun o => o.elim (Q base).core (fun i => (Q i).core)
  let working := fun o K => ((M o).data.plan K).working
  have item (o : Option I) (K : PacketRequest m n k b) :
      (working o K).labels = (buildInitialSourcePlan (native o) K).working.labels ∧
      (working o K).domainUses = (buildInitialSourcePlan (native o) K).working.domainUses ∧
      (working o K).transitions = (buildInitialSourcePlan (native o) K).working.transitions ∧
      (working o K).ordinaryDomainRequirements = K.ordinaryDomainRequirements := by
    cases o with
    | none =>
      obtain ⟨q,rooms,side,small,large,hPlan,_⟩ := plan
      have eq := replayedWorkingPlan_eq joint hPlan K
      have h := concreteChartPlan_initialSourceItems (origin base) (trace base)
        (raiseRequestJetOrder K q)
      change ((M none).data.plan K).working.labels = _ ∧
        ((M none).data.plan K).working.domainUses = _ ∧
        ((M none).data.plan K).working.transitions = _ ∧
        ((M none).data.plan K).working.ordinaryDomainRequirements = _
      rw [replayedWorkingData_eq rfl contextData K,eq]
      exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.trans (buildInitialSourcePlan_requirements _ _)⟩
    | some i =>
      have h := concreteChartPlan_initialSourceItems (origin i) (trace i) K
      change ((M (some i)).data.plan K).working.labels = _ ∧
        ((M (some i)).data.plan K).working.domainUses = _ ∧
        ((M (some i)).data.plan K).working.transitions = _ ∧
        ((M (some i)).data.plan K).working.ordinaryDomainRequirements = _
      rw [replayedWorkingData_eq (members i) (memberData i) K]
      exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.trans (buildInitialSourcePlan_requirements _ _)⟩
  refine ⟨?_,?_,?_⟩
  · intro K
    have read := item none K
    change ((M none).data.plan K).working.labels = _ ∧
      ((M none).data.plan K).working.domainUses = _ ∧
      ((M none).data.plan K).working.transitions = _ ∧ _ at read
    rw [replayedWorkingData_eq rfl contextData K] at read
    exact ⟨read.1,read.2.1,read.2.2.1⟩
  · intro lists
    obtain ⟨pulled,ok⟩ :=
      literalSourcePlans_crossCoreDomains_exists R.core native working
        (fun o K => ⟨(item o K).1,(item o K).2.1,(item o K).2.2.1⟩) order lists
    refine ⟨pulled,?_⟩
    intro K J U h
    apply ok K J U
    change PacketRequest.NewBaseItemDomain R.core lists
      (order.foldr (fun i acc => Hilbert16.OwningSymbols.unionReq ((M i).data.plan K).working acc) K)
      (order.foldr (fun i acc => Hilbert16.OwningSymbols.unionReq ((M i).data.plan J).working acc) J) U
    rw [← literal K,← literal J]
    exact h
  · intro K U
    rw [literal K]
    clear literal
    induction order with
    | nil => rfl
    | cons o order ih =>
      change U ∈ (working o K).ordinaryDomainRequirements ++
        (order.foldr (fun j acc => Hilbert16.OwningSymbols.unionReq (working j K) acc)
          K).ordinaryDomainRequirements ↔ U ∈ K.ordinaryDomainRequirements
      rw [List.mem_append,(item o K).2.2.2,ih,or_self]

private theorem replayedBaseRoomFits
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {β : Type} [Fintype β] (C : PacketCore Tag F n b) (M : β → PacketCore Tag F n b)
    {R R' : PacketRequest m n k b}
    (h : OrdinaryRoomFits (jointFrameCore C M) R R') : OrdinaryRoomFits C R R' := by
  refine ⟨h.1,h.2.1,fun U hU => h.2.2 U ?_⟩
  rcases hU with ⟨t,ht,hn,hU⟩ | ⟨x,hx,hn,hU⟩ | ⟨u,hu,hn,hU⟩
  · exact Or.inl ⟨t,ht,hn,List.mem_append_left _ hU⟩
  · exact Or.inr (Or.inl ⟨x,hx,hn,List.mem_append_left _ hU⟩)
  · exact Or.inr (Or.inr ⟨u,hu,hn,List.mem_append_left _ hU⟩)

/-- The literal replay context keeps a fitted request inside the fixed
box of its joint plan and the common chart.
Source: `03-separation.tex:91–112`, `04-calculus.tex:95–127,1107–1129`. -/
theorem replayedNativeContext_keeps
    {m n k a : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {E E₀ : FlagChartExtension D} {V : Set (Space k)}
    {K : ScalarKernel a} {model : PrimitiveCertificate K}
    {input : PrimitiveFlagMap model D} {word : List (Fin a)} {array : PairedArray m n b}
    {X : ChartDispersal input word array E₀}
    {I : Type} [Finite I]
    (Q₀ R : ChartFramePacket input word E V)
    (trace : ChartFrameCohortPlanTrace X Q₀)
    {O : Set (ComplexSpace n)} (fixed : ConcreteChartDispersalFixedRoom X O)
    (inside : E.domain ⊆ O)
    (members : I → PacketCore (FlagLift F) F n b)
    (core : letI := Fintype.ofFinite I; R.core = jointFrameCore Q₀.core members)
    (provenance : JointFramePlanRoomProvenance Q₀ members R) :
    ∃ B : Set (ComplexSpace n),
      (∀ L, (R.data.plan L).working.ordinary.larger ⊆ B) ∧
      ∀ L : PacketRequest m n k b,
        L.ordinary.larger ⊆ E.chartRoomSet → L.ordinary.larger ⊆ B →
        OrdinaryRoomFits R.core (PacketRequest.empty L.ordinary)
          { (R.data.plan L).working with ordinaryDomainRequirements := [] } →
        (R.data.plan L).working.ordinary = L.ordinary := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  obtain ⟨B,q,rooms,side,small,large,_,_,plan,_,hinside,keeps⟩ := provenance
  have work (L : PacketRequest m n k b) :=
    replayedWorkingPlan_eq core plan L
  refine ⟨B,fun L => ?_,?_⟩
  · rw [work L]
    exact hinside L
  · intro L chart inB fit
    have chartEq : (E.fitChartRequest L).ordinary = L.ordinary := E.fitChartRoom_of_subset chart
    have jointFit : OrdinaryRoomFits (jointFrameCore Q₀.core members)
        (PacketRequest.empty L.ordinary)
        { (raisePlan q Q₀.data.plan L).working with ordinaryDomainRequirements := [] } := by
      rw [← core]
      rw [work L] at fit
      exact fit
    have baseFit := replayedBaseRoomFits Q₀.core members jointFit
    let raised := raiseRequestJetOrder L q
    have original := replayedWorkingPlan_eq trace.core trace.plan raised
    rw [X.restrictPlan_working trace.shrink raised] at original
    have originalFit : OrdinaryRoomFits X.core (PacketRequest.empty (E.fitChartRequest raised).ordinary)
        { (X.plan (E.fitChartRequest raised)).working with ordinaryDomainRequirements := [] } := by
      change OrdinaryRoomFits Q₀.core (PacketRequest.empty L.ordinary)
        { (Q₀.data.plan raised).working with ordinaryDomainRequirements := [] } at baseFit
      rw [original,trace.core] at baseFit
      change OrdinaryRoomFits X.core (PacketRequest.empty (E.fitChartRequest L).ordinary) _
      rw [chartEq]
      exact baseFit
    have inRoom : (E.fitChartRequest raised).ordinary.larger ⊆ O :=
      fun z hz => inside (E.fitChartRoom_larger _ hz).1
    have baseRoom : (raisePlan q Q₀.data.plan L).working.ordinary = L.ordinary := by
      change (Q₀.data.plan raised).working.ordinary = L.ordinary
      rw [original,frameConcreteFittedPlan_keeps fixed trace.shrink raised inRoom originalFit]
      exact chartEq
    have fitsOriginalRoom : OrdinaryRoomFits (jointFrameCore Q₀.core members)
        (PacketRequest.empty (raisePlan q Q₀.data.plan L).working.ordinary)
        { (raisePlan q Q₀.data.plan L).working with ordinaryDomainRequirements := [] } := by
      rw [baseRoom]
      exact jointFit
    have originalRoomIn : (raisePlan q Q₀.data.plan L).working.ordinary.larger ⊆ B := by
      rw [baseRoom]
      exact inB
    rw [work L]
    exact (keeps L originalRoomIn fitsOriginalRoom).trans baseRoom

/-- A fit on the joint replay context pays the actual native source
items of the selected member on the same input room. The context's plan
lists the fixed zeros, as each of its source plans does.
Source: `03-separation.tex:91–112`, `04-calculus.tex:95–127,1107–1129`. -/
theorem replayedNativeMember_fits
    {m n k a : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {E : FlagChartExtension D} {V : Set (Space k)}
    {K : ScalarKernel a} {model : PrimitiveCertificate K}
    {input : PrimitiveFlagMap model D} {word : List (Fin a)}
    {I : Type} [Finite I]
    (Q₀ R : ChartFramePacket input word E V)
    {arity : I → ℕ} {kernel : ∀ i, ScalarKernel (arity i)}
    {models : ∀ i, PrimitiveCertificate (kernel i)}
    {args : ∀ i, PrimitiveFlagMap (models i) D} {words : ∀ i, List (Fin (arity i))}
    {array : I → PairedArray m n b} {original : I → FlagChartExtension D}
    {X : ∀ i, ChartDispersal (args i) (words i) (array i) (original i)}
    (Q : ∀ i, ChartFramePacket (args i) (words i) E V)
    (core : letI := Fintype.ofFinite I; R.core = jointFrameCore Q₀.core fun i => (Q i).core)
    (i : I) (origin : ConcreteChartDispersalOrigin (X i))
    (trace : ChartFrameCohortPlanTrace (X i) (Q i)) (L : PacketRequest m n k b)
    (zeros : ListsFixedZeros R.core (R.data.plan L).working)
    (fit : OrdinaryRoomFits R.core (PacketRequest.empty L.ordinary)
      { (R.data.plan L).working with ordinaryDomainRequirements := [] }) :
    OrdinaryRoomFits (Q i).core (PacketRequest.empty L.ordinary)
      { ((Q i).data.plan L).working with ordinaryDomainRequirements := [] } := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  have item := concreteChartPlan_initialSourceItems origin trace L
  refine ⟨?_,?_,?_⟩
  · intro sg α terminal new
    have initial : PacketRequest.NewLabel (Q i).core (PacketRequest.empty L.ordinary)
        (buildInitialSourcePlan (Q i).core L).working sg α := by
      simpa only [PacketRequest.NewLabel,item.1,item.2.1,item.2.2.1] using new
    have refines := (R.data.plan L).refines
    generalize (R.data.plan L).working = W at zeros refines fit
    rw [core] at zeros fit
    exact jointFit_memberTerminal Q₀.core (fun j => (Q j).core) i L W refines zeros fit sg α terminal initial
  · intro U hU _
    exact False.elim (List.not_mem_nil hU)
  · intro U hU
    rcases hU with ⟨t,_,_,hU⟩ | ⟨x,_,_,hU⟩ | ⟨u,_,_,hU⟩
    all_goals
      rw [trace.core] at hU
      exact False.elim (List.not_mem_nil hU)

/-- The selected original member retains a full fit in its fixed
ordinary room, after restriction to the common chart.
Source: `03-separation.tex:91–112`, `04-calculus.tex:95–127,1107–1129`. -/
theorem replayedNativeMember_keeps
    {m n k a : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {E E₀ : FlagChartExtension D} {V : Set (Space k)}
    {K : ScalarKernel a} {model : PrimitiveCertificate K}
    {input : PrimitiveFlagMap model D} {word : List (Fin a)} {array : PairedArray m n b}
    {X : ChartDispersal input word array E₀} (Q : ChartFramePacket input word E V)
    (trace : ChartFrameCohortPlanTrace X Q)
    {O : Set (ComplexSpace n)} (fixed : ConcreteChartDispersalFixedRoom X O)
    (inside : E.domain ⊆ O) (L : PacketRequest m n k b)
    (chart : L.ordinary.larger ⊆ E.chartRoomSet)
    (fit : OrdinaryRoomFits Q.core (PacketRequest.empty L.ordinary)
      { (Q.data.plan L).working with ordinaryDomainRequirements := [] }) :
    (Q.data.plan L).working.ordinary = L.ordinary := by
  have work := replayedWorkingPlan_eq trace.core trace.plan L
  rw [X.restrictPlan_working trace.shrink L] at work
  have chartEq : (E.fitChartRequest L).ordinary = L.ordinary := E.fitChartRoom_of_subset chart
  have fitsOriginal : OrdinaryRoomFits X.core (PacketRequest.empty (E.fitChartRequest L).ordinary)
      { (X.plan (E.fitChartRequest L)).working with ordinaryDomainRequirements := [] } := by
    rw [work,trace.core] at fit
    rw [chartEq]
    exact fit
  have room : (E.fitChartRequest L).ordinary.larger ⊆ O :=
    fun z hz => inside (E.fitChartRoom_larger _ hz).1
  exact (congrArg PacketRequest.ordinary work).trans
    ((frameConcreteFittedPlan_keeps fixed trace.shrink L room fitsOriginal).trans chartEq)

/-- The selected raised and reroomed chart plans stay in the same common
chart room. The original trace supplies the room inclusion.
Source: `04-calculus.tex:95–127,1107–1129`. -/
theorem replayedNativeContext_chart_room
    {m n k a : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {E E₀ : FlagChartExtension D} {V : Set (Space k)}
    {K : ScalarKernel a} {model : PrimitiveCertificate K}
    {input : PrimitiveFlagMap model D} {word : List (Fin a)} {array : PairedArray m n b}
    {X : ChartDispersal input word array E₀}
    {I : Type} [Finite I]
    (Q₀ R : ChartFramePacket input word E V) (trace : ChartFrameCohortPlanTrace X Q₀)
    (members : I → PacketCore (FlagLift F) F n b)
    (core : letI := Fintype.ofFinite I; R.core = jointFrameCore Q₀.core members)
    (plan : JointFramePlanProvenance Q₀ members R)
    (L : PacketRequest m n k b) :
    (R.data.plan L).working.ordinary.larger ⊆ E.chartRoomSet := by
  let _ : Fintype I := Fintype.ofFinite I
  obtain ⟨q,rooms,side,small,large,stored,_⟩ := plan
  have work := replayedWorkingPlan_eq core stored L
  let raised := raiseRequestJetOrder L q
  have original := replayedWorkingPlan_eq trace.core trace.plan raised
  rw [X.restrictPlan_working trace.shrink raised] at original
  rw [work]
  change (rooms L).larger ⊆ E.chartRoomSet
  apply (large L).trans
  change (Q₀.data.plan raised).working.ordinary.larger ⊆ E.chartRoomSet
  rw [original]
  exact (X.plan (E.fitChartRequest raised)).refines.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
    (E.fitChartRoom_larger _)

/-- The literal native preparation retains both parts of the later
ordinary room after the fixed new-item guards have been paid.
Source: `03-separation.tex:91–112`, `04-calculus.tex:95–127,1107–1129`. -/
theorem replayedNativePreparation_controls
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} {E : FlagChartExtension D} {V : Set (Space k)}
    {I : Type} [Finite I]
    {arity : I → ℕ} {kernel : ∀ i, ScalarKernel (arity i)}
    {model : ∀ i, PrimitiveCertificate (kernel i)}
    {input : ∀ i, PrimitiveFlagMap (model i) D} {word : ∀ i, List (Fin (arity i))}
    {array : I → PairedArray m n b} {original : I → FlagChartExtension D}
    {X : ∀ i, ChartDispersal (input i) (word i) (array i) (original i)}
    (Q : ∀ i, ChartFramePacket (input i) (word i) E V)
    (origin : ∀ i, ConcreteChartDispersalOrigin (X i))
    (trace : ∀ i, ChartFrameCohortPlanTrace (X i) (Q i)) (base : I)
    (O : I → Set (ComplexSpace n)) (fixed : ∀ i, ConcreteChartDispersalFixedRoom (X i) (O i))
    (inside : ∀ i, E.domain ⊆ O i)
    (R : ChartFramePacket (input base) (word base) E V)
    (joint : letI := Fintype.ofFinite I; R.core = jointFrameCore (Q base).core fun i => (Q i).core)
    (plan : JointFramePlanProvenance (Q base) (fun i => (Q i).core) R)
    (rooms : JointFramePlanRoomProvenance (Q base) (fun i => (Q i).core) R)
    (own : ∀ K, OrdinaryRoomFits R.core (PacketRequest.empty (R.data.plan K).working.ordinary)
      { (R.data.plan K).working with ordinaryDomainRequirements := [] })
    (Y : I → FrameAtom R.core) (members : ∀ i, (Y i).core = (Q i).core)
    (M : ∀ o : Option I, ChartFrameMember E R.regular
      (Option.elim o (FrameAtom.context R.core) Y).core)
    (contextData : HEq (M none).data R.data)
    (memberData : ∀ i, HEq (M (some i)).data (Q i).data)
    (order : List (Option I))
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (literal : ∀ K, prepare K = order.foldr
      (fun o acc => Hilbert16.OwningSymbols.unionReq ((M o).data.plan K).working acc) K)
    (prepares : ∀ o K, ((M o).data.plan K).working.Refines (prepare K)) :
    PreparationDomainPullbacks R.core prepare ∧ GuardedPreparationFits R.core prepare ∧
      NativeFiniteRooms.KeepsRooms R.core prepare := by
  obtain ⟨items,domains,requirements⟩ := replayedNativePreparation_domains Q origin trace base R joint plan
    Y members M contextData memberData order prepare literal
  obtain ⟨guards,pulls⟩ :=
    initialSourcePlan_crossCoreDomains_exists (Q base).core R.core ItemDomainLists.empty
  obtain ⟨B,box,keeps⟩ :=
    replayedNativeContext_keeps (Q base) R (trace base) (fixed base) (inside base)
      (fun i => (Q i).core) joint rooms
  have contextWorking (K : PacketRequest m n k b) :=
    replayedWorkingData_eq rfl contextData K
  have guarded := GuardedPreparationFits.of_pullbacks R.core prepare domains
    (fun K U h => (requirements K U).mp h)
  refine ⟨domains,guarded,guards,?_⟩
  intro K L small large pay
  have inInitial : L.ordinary.larger ⊆ (R.data.plan K).working.ordinary.larger := by
    have h := (prepares none K).2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [contextWorking K] at h
    exact large.trans h
  have fit := NativeFiniteRooms.clearedFit_of_own R.core (R.data.plan K).working
    (R.data.plan L).working L.ordinary inInitial (own K) (by
      intro U required
      apply pay U
      apply pulls K L U
      simpa only [PacketRequest.NewBaseItemDomain,(items K).1,(items K).2.1,(items K).2.2,
        (items L).1,(items L).2.1,(items L).2.2] using required)
  have chart := inInitial.trans
    (replayedNativeContext_chart_room (Q base) R (trace base) (fun i => (Q i).core) joint plan K)
  have contextRoom := keeps L chart (inInitial.trans (box K)) fit
  have native := (listsFixedZeros_buildInitialSourcePlan (Q base).core L).of_core R.core
  have zeros : ListsFixedZeros R.core (R.data.plan L).working :=
    ⟨(items L).1.symm ▸ native.1, (items L).2.1.symm ▸ native.2⟩
  have wholeRoom (o : Option I) : ((M o).data.plan L).working.ordinary = L.ordinary := by
    cases o with
    | none => rw [contextWorking L]; exact contextRoom
    | some i =>
      rw [replayedWorkingData_eq (members i) (memberData i) L]
      exact replayedNativeMember_keeps (Q i) (trace i) (fixed i) (inside i) L chart
        (replayedNativeMember_fits (Q base) R Q joint i (origin i) (trace i) L zeros fit)
  have foldRooms (l : List (Option I)) :
      let fold := l.foldr (fun o acc => Hilbert16.OwningSymbols.unionReq ((M o).data.plan L).working acc) L
      L.ordinary.smaller ⊆ fold.ordinary.smaller ∧ L.ordinary.larger ⊆ fold.ordinary.larger := by
    induction l with
    | nil => exact ⟨Subset.rfl,Subset.rfl⟩
    | cons o l ih =>
      exact ⟨fun z hz => ⟨by simpa only [wholeRoom o] using hz,ih.1 hz⟩,
        fun z hz => ⟨by simpa only [wholeRoom o] using hz,ih.2 hz⟩⟩
  rw [literal L]
  exact foldRooms order

#print axioms replayedNativePreparation_domains
#print axioms replayedNativeContext_keeps
#print axioms replayedNativeMember_fits
#print axioms replayedNativeMember_keeps
#print axioms replayedNativeContext_chart_room
#print axioms replayedNativePreparation_controls

end Hilbert16.CleanRoom
