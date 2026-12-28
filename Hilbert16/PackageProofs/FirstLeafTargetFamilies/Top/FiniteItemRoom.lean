import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.AnnouncedItems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FiniteItemRoom
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildItems
import Hilbert16.RootTargets.RootRequest
/-!
# Ordinary rooms for the finite requested item domains

The root request and the finite child transitions use a fixed finite list
of labels, transitions and collar uses. Their item domains share a complex
neighbourhood of the ordinary germ point, chosen before the test families.
Source: 03-separation.tex:91–98,1065–1116,1146–1162,1211–1224.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- All item domains of the prescribed leaf visits, including the labels
announced at the first band and the later background atlas coefficients. -/
def firstLeafItemDomains (C : PacketCore Tag F n b) (ell : Space m) :
    Set (Set (ComplexSpace n)) :=
  FirstLeafProbeFamilies.firstLeafItemDomains C ell

/-- Item domains fit the current room and the labels of the prescribed
visits have already been announced. -/
def SelectedLeafItems (C : PacketCore Tag F n b) (ell : Space m)
    (R : PacketRequest m n k b) : Prop :=
  (∀ U ∈ firstLeafItemDomains C ell, closure R.ordinary.larger ⊆ U) ∧
  FirstLeafProbeFamilies.probeAnnouncedLabels C ell ⊆ R.labels

/-- A refinement preserves the announcements and can only shrink the ordinary room. -/
theorem SelectedLeafItems.of_refines {ell : Space m} {R Q : PacketRequest m n k b}
    (items : SelectedLeafItems C ell R) (refines : R.Refines Q) : SelectedLeafItems C ell Q :=
  ⟨fun U mem => (closure_mono refines.2.2.2.2.2.2.2.2.2.2.2.2.1).trans (items.1 U mem),
    items.2.trans (fun _ hl => refines.1 hl)⟩

/-- Every selected or earlier child domain belongs to the prechosen finite list. -/
theorem leafChildDomains_item_mem (C : PacketCore Tag F n b) (ell : Space m)
    (p : Fin m) (a : ℝ)
    (ha : a = ell p ∨ a ∈ earlierChildSet C p ell (ell p))
    {U : Set (ComplexSpace n)} (hU : U ∈ leafChildDomains C ell p a) :
    U ∈ firstLeafItemDomains C ell :=
  FirstLeafProbeFamilies.probeChildDomains_item_mem C ell p a ha hU

/-- Every root-label domain belongs to the fixed finite list.
Source: 03-separation.tex:91–98,1211–1224. -/
theorem root_label_item_mem (C : PacketCore Tag F n b) (ell : Space m)
    {x : Bool × PacketLabel m} (hx : x ∈ Hilbert16.RootTargets.rootLabels m)
    {U : Set (ComplexSpace n)} (hU : U ∈ C.labelDomains x) :
    U ∈ firstLeafItemDomains C ell :=
  FirstLeafProbeFamilies.root_label_item_mem C ell hx hU

/-- Shrink any previously chosen positive radius to fit every item domain
of the fixed finite calculation. The new radius still has positive slack.
Source: 03-separation.tex:91–98,1065–1116,1146–1162,1211–1224. -/
theorem first_leaf_item_radius (C : PacketCore Tag F n b) (ell : Space m)
    (r : ℝ) (hr : 0 < r) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r ∧
      ∀ U ∈ firstLeafItemDomains C ell, Metric.closedBall (fun j => (b j : ℂ)) ρ ⊆ U :=
  FirstLeafProbeFamilies.first_leaf_item_radius C ell r hr

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
