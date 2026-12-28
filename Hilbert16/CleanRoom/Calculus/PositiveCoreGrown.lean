import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Grown configurations within controls

The response of a configuration has the label growth of every request which its working request extends, at the
growth constant of the datum: this is the growth clause of the continuation for the response it returns, also for every
request whose labels, uses, derivative words and transitions the working request asks. The family of a configuration is
within some controls, and its working request may ask the finite demands of a list of requests.
Source: `03-separation.tex:149–156`; `04-calculus.tex:288–304`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The response of a configuration has the label growth of every request which the working request extends, at the
growth constant of the datum (the growth clause of the continuation for the response it returns). -/
def CoreConfiguration.Grown {D : PacketData C} {continuation : RoomComplexPathSupply C D} {room : Set (ComplexSpace n)}
    {words : PacketRequest m n k b} (c : CoreConfiguration D continuation room words) : Prop :=
  ∀ L : PacketRequest m n k b, L.GrowthExtension c.Q → ∃ H : RateThreshold m,
    (∀ e ∈ H.comparisons, RateGapExpression e.1) ∧
    PacketLabelGrowthAt c.O.family c.O.evaluation L H (D.uniform_forward_anchors.growthBound L)

/-- The family of a configuration is within some controls. -/
def CoreConfiguration.Within {D : PacketData C} {continuation : RoomComplexPathSupply C D}
    {room : Set (ComplexSpace n)} {words : PacketRequest m n k b} (c : CoreConfiguration D continuation room words) :
    Prop :=
  ∃ K : FamilyControls m, c.A.WithinControls K

/-- The response of a configuration has the label growth of every request whose labels, uses, derivative words and
transitions the working request asks, at the growth constant of the datum (the growth clause of the continuation on the
working request). -/
def CoreConfiguration.Asked {D : PacketData C} {continuation : RoomComplexPathSupply C D} {room : Set (ComplexSpace n)}
    {words : PacketRequest m n k b} (c : CoreConfiguration D continuation room words) : Prop :=
  ∀ L : PacketRequest m n k b, L.labels ⊆ (D.plan c.Q).working.labels →
    (∀ u ∈ L.domainUses, u ∈ (D.plan c.Q).working.domainUses) → L.derivatives ⊆ (D.plan c.Q).working.derivatives →
    (∀ t ∈ L.transitions, t ∈ (D.plan c.Q).working.transitions) → ∃ H : RateThreshold m,
    (∀ e ∈ H.comparisons, RateGapExpression e.1) ∧
    PacketLabelGrowthAt c.O.family c.O.evaluation L H (D.uniform_forward_anchors.growthBound L)

/-- The working request of a configuration asks the finite demands of every member of a list of requests. -/
def CoreConfiguration.Demands {D : PacketData C} {continuation : RoomComplexPathSupply C D}
    {room : Set (ComplexSpace n)} {words : PacketRequest m n k b} (c : CoreConfiguration D continuation room words)
    (E : List (PacketRequest m n k b)) : Prop :=
  ∀ e ∈ E, JointGrowth.DemandsIn e (D.plan c.Q).working

#print axioms CoreConfiguration.Grown
#print axioms CoreConfiguration.Asked
#print axioms CoreConfiguration.Demands
#print axioms CoreConfiguration.Within

end Hilbert16.CleanRoom
