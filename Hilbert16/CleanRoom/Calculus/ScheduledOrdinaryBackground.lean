import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DerivativeMember
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticCore
import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticRule
import Hilbert16.CleanRoom.Calculus.ScheduledGatherBackground
import Hilbert16.CleanRoom.Calculus.ScheduledSourceBackground
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawCoordinateRule
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawOperandMap
import Hilbert16.OrdinaryPacketPackages.Coordinate.Requests
/-! # The prepared background domains of an ordinary function

The coordinate and ordinary analytic evaluations add the parent label
and the main fringe use of its zero child. All their new background reads
were already paid in the closure of the finite request.
Source: `03-separation.tex:91–112,142–147,191–205`;
`04-calculus.tex:34–77,101–158,223–241,291–313`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q : PacketRequest m n k b} {P Z : FrameAtom C}

theorem BackgroundRoomFits.coordinateSource (fit : BackgroundRoomFits C R Q) :
    BackgroundRoomFits C R (OrdinaryPacketPackages.coordinateSource Q) := by
  intro l sign label last added
  apply fit l sign label last
  rcases added with tr | ⟨u, member, fresh, node, rest⟩ | tr |
    ⟨t, ht, ⟨side, u, mem, fresh, node, act⟩, rest⟩
  · exact Or.inl tr
  · rcases mem_coordinateSource_uses.mp member with used | extra
    · exact Or.inr (Or.inl ⟨u, used, fresh, node, rest⟩)
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp extra
    cases node
  · exact Or.inr (Or.inr (Or.inl tr))
  · rcases mem_coordinateSource_uses.mp mem with given | extra
    · exact Or.inr (Or.inr (Or.inr ⟨t, ht, ⟨side, u, given, fresh, node, act⟩, rest⟩))
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp extra
    cases node

def OperandMap.BackgroundDomains (f : OperandMap P Z) : Prop :=
  ∀ {R Q : PacketRequest m n k b} {room : OrdinaryRoom n b}, f.Closed R → R.Refines (f.next Q) →
    OrdinaryRoomFits Z.core (R.withRoom room) Q → BackgroundRoomFits Z.core (R.withRoom room) Q →
    BackgroundRoomFits P.core ((f.map.prepare R).withRoom room) (f.map.prepare (f.next Q))

theorem OperandMap.BackgroundDomains.rule {V : ServedChart C} {Y : Fin v → FrameAtom C} {x : Fin v}
    {f : OperandMap (Y x) Z} (paid : f.BackgroundDomains) (G : Fin v → PacketRequest m n k b → ℝ)
    (shape : ∀ Q Q', Q.SameGrowthShape Q' → G x Q = G x Q') :
    (f.rule (V := V) G shape).KeepsBackground := by
  intro o R Q room closed later main bg
  change BackgroundRoomFits (Y x).core ((f.need (G x) R).withRoom room) (f.need (G x) (f.next Q))
  rw [f.need_eq, f.need_eq]
  exact paid closed later main bg

theorem coordinateOperandMap_background (P : RealPacketField Tag F n b) (j : Fin n) :
    (coordinateOperandMap P j).BackgroundDomains := by
  intro R Q room closed _ _ fit
  have full := BackgroundRoomFits.coordinateSource (BackgroundRoomFits.sourceNext fit closed)
  have covered := (refines_iff.mp ((coordinateOperandMap P j).map.refines R)).2
  exact BackgroundRoomFits.over (W := (((coordinateOperandMap P j).map.prepare R).withRoom room)) full
    ⟨covered.labels, covered.words, covered.uses, covered.transitions, covered.normalizations, covered.named⟩ subset_rfl

theorem ordinaryOperandMap_background (L : OrdinaryAnalytic.Datum n b)
    (inside : ∀ x ∈ C.realDomain, (fun i => (x (Fin.castAdd k i) : ℂ)) ∈ L.domain) :
    (L.operandMap C inside).BackgroundDomains := by
  intro R Q room closed _ _ fit
  have full := BackgroundRoomFits.coordinateSource (BackgroundRoomFits.sourceNext fit closed)
  have covered := (refines_iff.mp ((L.operandMap C inside).map.refines R)).2
  exact BackgroundRoomFits.over (W := (((L.operandMap C inside).map.prepare R).withRoom room)) full
    ⟨covered.labels, covered.words, covered.uses, covered.transitions, covered.normalizations, covered.named⟩ subset_rfl

#print axioms BackgroundRoomFits.coordinateSource
#print axioms OperandMap.BackgroundDomains.rule
#print axioms coordinateOperandMap_background
#print axioms ordinaryOperandMap_background

end Hilbert16.CleanRoom.JointGrowth
