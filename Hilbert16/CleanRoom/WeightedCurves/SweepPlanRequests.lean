import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartLeaf
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawOwnMember
/-! # Fitted requests with the ordinary jets of the sweeps

The finite request sets the floor of the ordinary Taylor order. Its
angles, side parameters and ordinary room are still those of the
fitted request. A chart packet may use its own open sweep box.
Source: `03-separation.tex:91–112,149–172`; `04-calculus.tex:101–109,199–202,223–241`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Z : FrameAtom C}

/-- Set the Taylor floor before the packet chooses its fitted plan. -/
def requestTaylorFloor (R : PacketRequest m n k b) (d : ℕ) : PacketRequest m n k b :=
  { R with taylorOrder := max R.taylorOrder d }

private theorem requestTaylorFloor_later (R : PacketRequest m n k b) (d : ℕ) :
    LaterRequestExtension R (requestTaylorFloor R d) := by
  have self := later_withRoom R subset_rfl subset_rfl
  have core := (refines_iff.mp R.refines_refl)
  have dmd := core.2
  exact ⟨refines_iff.mpr ⟨{ core.1 with taylor := le_max_left _ _ },
    ⟨dmd.labels, dmd.words, dmd.uses, dmd.transitions, dmd.normalizations, dmd.named⟩⟩, self.2⟩

/-- Request the fixed Taylor floor in the plan itself, including at the
start of any history. Asking for that floor leaves the subsequent
ordinary room fitting condition unchanged. -/
def OwnPlanRequests.withTaylorFloor (own : OwnPlanRequests Z) (d : ℕ) : OwnPlanRequests Z where
  plan R := own.plan (requestTaylorFloor R d)
  plan_later R := laterExtension_trans (requestTaylorFloor_later R d) (own.plan_later _)
  plan_closed R := own.plan_closed _
  plan_transitions R := own.plan_transitions _
  plan_joins R := own.plan_joins _
  plan_named R := own.plan_named _
  plan_items h := own.plan_items ⟨h.labels, h.retainedJoins, h.domainUses, h.transitions, h.normalizations,
    h.ordinary, h.ordinaryDomainRequirements⟩
  plan_listItems h := own.plan_listItems ⟨h.labels, h.retainedJoins, h.domainUses, h.transitions, h.normalizations,
    h.ordinaryDomainRequirements⟩
  plan_before h := own.plan_before { h with taylorOrder := congrArg (fun t => max t d) h.taylorOrder }
  jetFloor := own.jetFloor
  taylorFloor := max own.taylorFloor d
  plan_floor R := ⟨(own.plan_floor _).1, max_le (own.plan_floor _).2
    ((le_max_right _ _).trans (refines_iff.mp (own.plan_later (requestTaylorFloor R d)).1).1.taylor)⟩
  plan_orders R := ⟨(own.plan_orders _).1, by
    exact (own.plan_orders (requestTaylorFloor R d)).2.trans
      (max_le (max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _)))
        ((le_max_left _ _).trans (le_max_right _ _)))⟩
  plan_keeps R₀ c positive R₁ step room fit := own.plan_keeps (requestTaylorFloor R₀ d) c positive
    (requestTaylorFloor R₁ d) (laterExtension_trans step (requestTaylorFloor_later R₁ d)) room fit
  plan_fits R₀ c positive R₁ step room fit := own.plan_fits (requestTaylorFloor R₀ d) c positive
    (requestTaylorFloor R₁ d) (laterExtension_trans step (requestTaylorFloor_later R₁ d)) room fit
  box := own.box
  box_open := own.box_open
  box_germ := own.box_germ
  box_ordinary := own.box_ordinary
  background_fits := own.background_fits

/-- Include an open sweep box among the ordinary room requirements. -/
def OwnPlanRequests.withBox (own : OwnPlanRequests Z) (O : Set (ComplexSpace n))
    (openO : IsOpen O) (center : complexify b ∈ O) : OwnPlanRequests Z :=
  { own with
    box := own.box ∩ O
    box_open := own.box_open.inter openO
    box_germ := ⟨own.box_germ, center⟩
    box_ordinary := fun t h => own.box_ordinary t h.1
    background_fits := fun R S inside => own.background_fits R S (inside.trans inter_subset_left) }

#print axioms OwnPlanRequests.withTaylorFloor
#print axioms OwnPlanRequests.withBox

end Hilbert16.CleanRoom.JointGrowth
