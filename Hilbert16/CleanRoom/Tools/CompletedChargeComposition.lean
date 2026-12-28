import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActiveBoundaries
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AllSites
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChargeScan
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorModeration
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.SingleLiftJacobians
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompletedStageChainTransfer
import Hilbert16.CleanRoom.Tools.RestrictionPlain
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
/-! # Monomial charges on the concatenated exact hit -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

namespace Factors

variable {m k : ℕ}

theorem inventory_append_CompletedChargeComposition (F : FlagSignature m k) (ps : List Instruction) (as bs : List (Change m k)) :
    inventory F ps (as ++ bs) = inventory F ps as ++ inventory F (ps ++ as.flatMap Change.instructions) bs := by
  induction as generalizing ps with
  | nil => simp [inventory]
  | cons a as ih =>
    simp only [List.cons_append,inventory,ih,List.flatMap_cons,List.append_assoc]

end Factors

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E D : Endpoint source}

namespace Segment

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The monomial charges of two exact-hit segments in one actual
history are moderate at the composed hit. The suffix uses the
controlling width of the preceding segment on its actual clock. -/
theorem chargesAtHits.extend_plain (C : Segment X I E) (S : Segment E E D)
    (plain : S.Plain) (hits : S.Hits) (ρ : ℕ → ℝ)
    (first : C.chargesAtHits ρ) (second : S.chargesAtHits (C.hitScale ρ)) :
    (C.extend S).chargesAtHits ρ := by
  obtain ⟨TagI,MI,KI,NI,dI,FI,bI,YI,BI,HI⟩ := I
  obtain ⟨TagE,ME,KE,NE,dE,FE,bE,YE,BE,HE⟩ := E
  have frame := C.earlier.frame
  change (⟨MI,KI,FI⟩ : Σ (m : ℕ) (k : ℕ), FlagSignature m k) = ⟨ME,KE,FE⟩ at frame
  cases frame
  have castEq : Change.cast C.sameFlag.symm C.sameFree.symm = id := funext fun _ => rfl
  have list := C.extend_changes S
  rw [castEq,List.map_id] at list
  have time : (C.extend S).hitScale ρ = C.hitScale ρ ∘ S.index := by
    change ρ ∘ HI.endpoint.indexAt D (C.earlier.trans S.earlier) = _
    rw [Endpoint.indexAt_trans,plain.index]
    rfl
  have scale : (fun a => HI.endpoint.field.scale ((C.extend S).atStart (D.anchors.point a))) =
      (fun a => HI.endpoint.field.scale (C.atStart (BE.point (S.index a)))) := by
    funext a
    rw [C.extend_atStart,Function.comp_apply,← plain.input,hits.exact_hit]
  intro γ member
  rw [list,Factors.inventory_append_CompletedChargeComposition,C.expands] at member
  rcases List.mem_append.mp member with mem | mem
  · obtain ⟨N,test⟩ := first γ mem
    change Factors.moderate γ (fun a => HI.endpoint.field.scale ((C.extend S).atStart (D.anchors.point a))) ((C.extend S).hitScale ρ)
    rw [scale,time]
    exact ⟨N,hits.strict.tendsto_atTop.eventually test⟩
  · have actual := (C.extend S).scale_at_suffix S.earlier C.sameFlag
    have readScale : (fun a => HE.endpoint.field.scale (S.atStart (D.anchors.point a))) =
        (fun a => HI.endpoint.field.scale ((C.extend S).atStart (D.anchors.point a))) := by
      funext a j
      exact congrFun (congrFun actual a) j
    have width : S.hitScale (C.hitScale ρ) = (C.extend S).hitScale ρ := by
      rw [time,plain.index]
      rfl
    have paid := second γ mem
    change Factors.moderate γ (fun a => HE.endpoint.field.scale (S.atStart (D.anchors.point a))) (S.hitScale (C.hitScale ρ)) at paid
    rw [readScale,width] at paid
    exact paid

end Segment

namespace Layout

variable {C : Segment X I E} {e r : ℕ}

/-- The full visible-order conditioning follows from the actual
terminal source room and inverse Jacobian, the monomial charges,
and storage of the initial ordinary coordinates. -/
theorem controlled_of_terminal_room (L : Layout C e r) (ok : L.Regular)
    (calculus : Packages.FormulaPacketClosure source)
    (ρ : ℕ → ℝ) (s pw loss : ℕ)
    (decay : Tendsto (C.hitScale ρ) atTop (𝓝 0))
    (positive : ∀ᶠ a in atTop, 0 < C.hitScale ρ a ∧ C.hitScale ρ a ≤ 1)
    (active : 0 < C.shape.length)
    (charges : C.chargesAtHits ρ)
    (start : C.structuralIndex s = 0) (stored : (C.earlier_stage s).StoresOrdinary)
    (room : RoomIn E.anchors.point (C.hitScale ρ) pw (frozenSlice C.oldFree E.anchors.point)
      E.field.core.realDomain)
    (jac : L.JacobianBound id L.anchor (C.hitScale ρ) loss) :
    ∀ order : ℕ, ∃ D : PrefixData I, L.Controlled D ρ order none := by
  intro order
  obtain ⟨p,_,_,profile⟩ := Layout.profile_of_jacobians_of_sites (X := X) order pw loss
  obtain ⟨D,inv,size,recs,exos,bounds⟩ := profile L ρ s (C.admitted_sites_of_calculus calculus) calculus.2.2.2 decay positive ok.2.1 active
    (Eventually.of_forall ok.1.fixed_inputs) charges start stored room jac ok.2.2.1
  refine ⟨D,ok.1,inv,recs,exos,?_⟩
  rwa [size]

/-- The selected terminal clock may be described through an exact
anchor comparison on a cofinal tail. The same room and inverse
power apply on that clock. -/
theorem controlled_of_reindexed_terminal_room (L : Layout C e r) (ok : L.Regular)
    (calculus : Packages.FormulaPacketClosure source)
    (ρ σ : ℕ → ℝ) (same : C.hitScale ρ =ᶠ[atTop] σ)
    (pw loss : ℕ) (decay : Tendsto σ atTop (𝓝 0))
    (positive : ∀ᶠ a in atTop, 0 < σ a ∧ σ a ≤ 1)
    (active : 0 < C.shape.length) (charges : C.chargesAtHits ρ) (stored : C.StoredStart)
    (room : RoomIn E.anchors.point σ pw (frozenSlice C.oldFree E.anchors.point) E.field.core.realDomain)
    (jac : L.JacobianBound id L.anchor σ loss) :
    ∀ order : ℕ, ∃ D : PrefixData I, L.Controlled D ρ order none := by
  obtain ⟨s,_,start,stores,_⟩ := stored
  obtain ⟨c,pos,inside⟩ := room
  have actualRoom : RoomIn E.anchors.point (C.hitScale ρ) pw (frozenSlice C.oldFree E.anchors.point)
      E.field.core.realDomain := by
    refine ⟨c,pos,?_⟩
    filter_upwards [same,inside] with a clock h
    simpa only [region,clock] using h
  obtain ⟨K,posK,inverse⟩ := jac
  have actualJac : L.JacobianBound id L.anchor (C.hitScale ρ) loss := by
    refine ⟨K,posK,?_⟩
    filter_upwards [same,inverse] with a clock h
    simpa only [clock] using h
  have actualPositive : ∀ᶠ a in atTop, 0 < C.hitScale ρ a ∧ C.hitScale ρ a ≤ 1 := by
    filter_upwards [same,positive] with a clock h
    simpa only [clock] using h
  exact L.controlled_of_terminal_room ok calculus ρ s pw loss (decay.congr' same.symm)
    actualPositive active charges start stores actualRoom actualJac

end Layout

#print axioms Factors.inventory_append_CompletedChargeComposition
#print axioms Segment.chargesAtHits.extend_plain
#print axioms Layout.controlled_of_terminal_room
#print axioms Layout.controlled_of_reindexed_terminal_room

end Hilbert16.CleanRoom
