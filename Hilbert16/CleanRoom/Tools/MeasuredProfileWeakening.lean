import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.HitWidthProfileTransfer
import Hilbert16.CleanRoom.Tools.PrefixWidthTransfer
import Hilbert16.CleanRoom.Tools.WidthPowerTransfer
import Hilbert16.CleanRoom.WidthScale
/-! # One conditioning profile at the two comparable widths

A fixed enlargement of the source and inverse power exponents
is valid at the original width itself, without changing record
accuracy. That same enlarged profile is used for the lower member
when its width is read at the corrected zero-section references.
Source: `05-elimination.tex:636–685,891–909,1009–1015`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e count : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I V J E : Endpoint source} {i : Fin (X.d+1)}
  {B : Segment X I V} {refs : Fin count ↪ Fin (I.n+I.k)} {plan : List (PendingStep I.m I.k)}
  {p : Retention I J} {s : ℕ → ℕ} {w : StageWidth J}
  {C : Segment X J E} {L : Layout C e count} {D : PrefixData J}
  {M order accuracy N : ℕ}

/-- Widen all conditioning exponents before accuracy, on the same
original width and with the same actual inverse-record estimate. -/
theorem MeasuredMember.weaken_profile (h : MeasuredMember i B plan refs p s w M order accuracy D C L)
    (reg : w.Regular J) (large : 1 ≤ N) :
    MeasuredMember i B plan refs p s w M order accuracy (D.weakenWidth N) C L := by
  obtain ⟨ok,keeps,consumes,records,extra,field,control,exogenous,v,clock,error⟩ := h
  obtain ⟨hits,prefixes,rec,exo,bounds⟩ := control
  let ρ := C.hitScale (w.current J ∘ J.anchors.point)
  have units : ∀ᶠ a in atTop, 0 < ρ a ∧ ρ a ≤ 1 :=
    (Endpoint.indexAt_strictMono C.earlier).tendsto_atTop.eventually
      (reg.vanishes.1.and (reg.vanishes.2.eventually (ge_mem_nhds one_pos)))
  have floor : ∀ᶠ a in atTop, 0 < ρ a ∧ ρ a ≤ 1 ∧ 0 < ρ a ∧ ρ a ≤ 1 ∧ ρ a^N ≤ ρ a := by
    filter_upwards [units] with a ha
    exact ⟨ha.1,ha.2,ha.1,ha.2,by simpa only [pow_one] using pow_le_pow_of_le_one ha.1.le ha.2 large⟩
  have bounds' := bounds.weakenWidthWithAccuracy (η := ρ) (N := N) (newAccuracy := some accuracy)
    (floor.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2⟩)
    (Eventually.of_forall fun _ q eq => by refine ⟨accuracy,rfl,?_⟩; cases eq; exact le_rfl)
  exact ⟨ok,keeps,consumes,records,extra,field,⟨hits,prefixes.weakenWidth floor,rec,exo,bounds'⟩,exogenous,v,clock,error⟩

variable {centers : List (ActiveCenter source)} {family : CenterRequests centers}

/-- The nested request list is unchanged by weakening the lower
member's conditioning profile at its own width. -/
theorem CoarseMember.weaken_profile (h : CoarseMember i B plan family refs p s w M order accuracy D C L)
    (reg : w.Regular J) (large : 1 ≤ N) :
    CoarseMember i B plan family refs p s w M order accuracy (D.weakenWidth N) C L :=
  ⟨h.1.weaken_profile reg large,h.2⟩

#print axioms MeasuredMember.weaken_profile
#print axioms CoarseMember.weaken_profile

end Hilbert16.CleanRoom
