import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LayoutSlots
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompositeCoarseThickness
import Hilbert16.CleanRoom.Tools.CompositePhysicalClock
import Hilbert16.CleanRoom.Tools.OuterPendingThickness
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.SelectedCompositeThickness
import Hilbert16.CleanRoom.Tools.StoredCenterRead
/-! # The common matched prefix of a higher-order thickness

The active prefix and its physical counterpart are completed
before choosing the thickness exponents. A lower request retains
its actual shared zero section, width and reference order. These
are the geometric premises of the composed coarse member.
Source: `05-elimination.tex:636–685,870–909,931–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination LiftRequest
open scoped Topology

variable {T : Type} {m n k e count pw tolerance : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y I V J K U Z : Endpoint source} {center : ActiveCenter source}
  {B : Segment X I V} {A₀ : Segment X X Y} {G : Segment X J K}
  {i : Fin (X.d+1)} {refs : Fin center.count ↪ Fin (I.n+I.k)}
  {p : Retention I J} {t : ℕ → ℕ} {w : StageWidth J} {data : PrefixData J}

/-- The completed regular prefix supplies the actual physical and
matched paths, fixed flag inventory and exact original references. -/
structure MatchedThicknessPrefix (B : Segment X I V) (A₀ : Segment X X Y) (G : Segment X J K)
    (p : Retention I J) (t : ℕ → ℕ) (w : StageWidth J) (data : PrefixData J)
    (refs : Fin count ↪ Fin (I.n+I.k)) (pw : ℕ) : Prop where
  dimension : J.n=K.n
  ordinary : X.n=Y.n
  free : X.k=Y.k
  structural : ∀ c ∈ G.changes, c.Structural
  keepOrd : ∀ a < J.n-X.n, ∀ sh ∈ G.shape, sh.keeps (.ordinary a) (.ordinary a)
  keep : ∀ i ∉ range G.retention.position, ∀ sh ∈ G.shape, sh.keeps (InputPlace.ofIndex i) (InputPlace.ofIndex i)
  regular : w.Regular J
  kept : J.AnchorsKept K G.earlier
  agrees : data.agrees G
  generators : G.GeneratorsAt K (w.current J ∘ J.anchors.point) data
  physical : A₀.Hits
  plain : A₀.Plain
  active : 0<G.shape.length
  valid : ∀ j c, G.changes[j]?=some c → G.validChange j c
  back : ∃ back : Space (X.n+X.k) → Space Y.n,
    (∀ x ∈ Y.field.core.realDomain, back (A₀.input x)=Y.field.ordinaryInput x) ∧
    ∃ C : ℝ, 0<C ∧ ∀ᶠ i in atTop,
      DifferentiableAt ℝ back (X.anchors.point (A₀.index i)) ∧ ‖fderiv ℝ back (X.anchors.point (A₀.index i))‖≤C
  power : 1≤pw
  room : RoomIn J.anchors.point (w.current J ∘ J.anchors.point) pw
    (frozenSlice G.retention.free J.anchors.point) J.field.core.realDomain
  quiet : G.QuietPrelude B.changes.length G.changes.length
  clock : G.clock=B.clock ∘ t
  node : ∀ i, G.retention.node i=p.node (B.retention.node i)
  freePosition : ∀ i, G.retention.free i=p.free (B.retention.free i)
  ordinaryPosition : ∀ i, G.retention.ordinary i=p.ordinary (B.retention.ordinary i)
  matched : ∃ (g : Retention V (G.stage B.changes.length)) (sub : ℕ → ℕ),
    g.LiteralStart sub ∧ HEq g.node p.node ∧ HEq g.free p.free
  literal : G.retention.LiteralStart G.clock
  originalStart : B.retention.LiteralStart B.clock
  aligned : I.AnchorsKept V B.earlier
  start : p.LiteralStart t
  initialClock : ∃ v : ℕ → ℕ, StrictMono v ∧ t=I.indexAt V B.earlier ∘ v
  references : References B refs

variable {C : Segment center.physical U Z} {L : Layout C e center.count}
  {R : LiftRequest Y K L} {u : StageWidth U} {plan : List (PendingStep I.m I.k)}

/-- The lower call on the literal zero section has exactly the
same inserted references, width, and ordered list that the fixed
ambient prefix prescribes. -/
structure MatchedThicknessLift (R : LiftRequest Y K L)
    (matched : MatchedThicknessPrefix B A₀ G p t w data refs pw) (i : Fin (X.d+1))
    (u : StageWidth U) (plan : List (PendingStep I.m I.k)) (tolerance : ℕ) : Prop where
  centerRead : Endpoint.RegularCenterRead Y center.physical (A₀.outputSlot i matched.physical.slots).val
    center.slot center.multiple R.center
  passive : R.retention.Passive
  insertion : R.retention.sameInsertion G.retention
  retainedSlots : ∀ j, (R.retention.slot j).val = j.val
  physicalMap : R.retention.AlongFree (fun x => G.input x=A₀.input (R.retention.project x))
  ambientWidth : EqOn (R.width.current K) (w.current J ∘ G.atStart) K.field.core.realDomain
  centerWidth : EqOn (u.current U) (R.width.current K ∘ K.inputAt U R.augmented.2.2.2.1) U.field.core.realDomain
  small : ∀ N : ℕ, ∀ᶠ j in atTop, |R.physicalWidth j| ≤ (R.width.current K (K.anchors.point j))^N
  mode : ∃ (d l : ℕ) (c : Space l) (floor : ThicknessFloor d l K.m K.k),
    R.mode=.thickness c 0 floor ∧ HEq floor.width.exponent w.exponent
  power : R.mode.power=tolerance+3
  recordPosition : ∀ j, R.liftSlots L.records j=Fin.cast (congrArg₂ Nat.add matched.dimension G.sameFree) (p.position (refs j))
  pending : ∃ lowerPlan : List (PendingStep I.m I.k),
    plan=.thickness :: .reorder 0 :: lowerPlan.map PendingStep.underThickness ∧
    List.Forall₂ (PendingStep.permits p w) lowerPlan
      (C.shape.map (cast (congrArg₂ Shape (R.augmented.2.2.2.1.current.choose.trans G.sameFlag.symm)
        (R.augmented.2.1.symm.trans G.sameFree.symm))))

end Hilbert16.CleanRoom
