import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartLeaf
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartFrame
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.RawPackets.ChartFrameProvenance
/-! # Chart dispersals as primitive leaves

A packet in a chart frame is a primitive leaf when it has chart plans and the named bounds (`ChartPlans`,
`PlannedChartBounds`). Both read only the core of the packet, its plans and its chart frame. So a chart dispersal
whose core and plans have the laws of chart plans and the named bounds gives a primitive leaf in the chart frame of its
own extension and free room; and an array is realized by primitive leaves in every chart frame inside an own one when
the restriction of one chart dispersal to each such frame can be chosen with these laws. Forgetting the two laws gives
back the realization of the array in every chart frame inside an own one.
Source: `03-separation.tex:91–112,149–205`; `04-calculus.tex:34–77,90–158`; `07-regular.tex:511–641`;
`11-counting.tex:838–871`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {κ : ScalarKernel a} {model : PrimitiveCertificate κ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {G : PrimitiveFlagMap model C} {word : List (Fin a)} {E : FlagChartExtension C}
  {array : PairedArray m n b}

/-- The laws of chart plans, read on one core and its plans: the plans read the angles only by keeping them, have
closed demands, keep the named domains, read only the items, the list items and the data before the ceiling, and raise
the orders at most to fixed floors which every plan reaches.
Source: `03-separation.tex:91–112,1211–1218`; `04-calculus.tex:34–77,128–158`. -/
structure PlanLaws (core : PacketCore (FlagLift F) F n b)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest core R) : Prop where
  angles : ∀ (R : PacketRequest m n k b) (c : Fin m → ℝ) (positive : ∀ j, 0 < c j),
    (plan (R.lowerAngles c positive)).working = (plan R).working.lowerAngles c positive
  closed : ∀ R, ClosedDemands core (plan R).working
  named : ∀ R, (plan R).working.ordinaryDomainRequirements = R.ordinaryDomainRequirements
  items : ∀ {R R' : PacketRequest m n k b}, R.SameItems R' → (plan R).working.SameItems (plan R').working
  listItems : ∀ {R R' : PacketRequest m n k b}, R.SameListItems R' →
    (plan R).working.SameListItems (plan R').working
  before : ∀ {R R' : PacketRequest m n k b}, R.SameBeforeCeiling R' →
    (plan R).working.SameBeforeCeiling (plan R').working
  floor : ∃ jet taylor : ℕ, ∀ R : PacketRequest m n k b,
    (jet ≤ (plan R).working.jetOrder ∧ taylor ≤ (plan R).working.taylorOrder) ∧
    (plan R).working.jetOrder ≤ max R.jetOrder jet ∧ (plan R).working.taylorOrder ≤ max R.taylorOrder taylor

/-- A chart packet has chart plans exactly when its core and plans have the laws of chart plans. -/
theorem chartPlans_iff_planLaws {V : Set (Space k)} (U : ChartFramePacket G word E V) :
    ChartPlans U ↔ PlanLaws U.core U.data.plan :=
  ⟨fun h => ⟨h.angles, h.closed, h.named, h.items, h.listItems, h.before, h.floor⟩,
    fun h => ⟨h.angles, h.closed, h.named, h.items, h.listItems, h.before, h.floor⟩⟩

/-- A chart dispersal is a primitive leaf when its core and plans have the laws of chart plans and, at the regular
chart frame of its extension, the named bounds.
Source: `03-separation.tex:91–112,149–205`; `04-calculus.tex:34–77,90–158`; `07-regular.tex:511–641`. -/
structure DispersalLeaf (X : ChartDispersal G word array E) : Prop where
  plans : PlanLaws X.core X.plan
  bounds : PlannedBoundsAll E (flagChartRegular E) X.core X.plan

/-- **A chart dispersal with the laws of a leaf is a primitive leaf in its own chart frame**: its packet there has its
core, its array, no transition, label or use domains, chart plans and the named bounds. -/
theorem DispersalLeaf.exists_chartLeaf {X : ChartDispersal G word array E} (leaf : DispersalLeaf X) :
    ∃ U : ChartFramePacket G word E X.freeDomain, U.core = X.core ∧ U.core.tree.array = array ∧
      (∀ t, U.core.transitionDomains t = []) ∧ (∀ x, U.core.labelDomains x = []) ∧
      (∀ u, U.core.useDomains u = []) ∧ ChartPlans U ∧ PlannedChartBounds U := by
  obtain ⟨U, hcore, hplan, -, harray, htrans, hlabels, huses⟩ := X.exists_chartFramePacket_with_core
  have transport : ∀ (core : PacketCore (FlagLift F) F n b)
      (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest core R), core = X.core → HEq plan X.plan →
      PlanLaws core plan ∧ PlannedBoundsAll E U.regular core plan := by
    rintro core plan rfl same
    obtain rfl := eq_of_heq same
    exact ⟨leaf.plans, leaf.bounds⟩
  obtain ⟨plans, bounds⟩ := transport U.core U.data.plan hcore hplan
  exact ⟨U, hcore, harray, htrans, hlabels, huses, (chartPlans_iff_planLaws U).mpr plans, bounds⟩

/-- An array is realized by primitive leaves in every chart frame inside an own one: for an own chart extension and an
own open free domain that contains a tail of the free reference inputs, every chart extension inside it and every open
free domain inside it that contains a tail of the free reference inputs carry a packet in that chart frame realizing
the array, with chart plans and the named bounds.
Source: `11-counting.tex:838–871`; `04-calculus.tex:34–77,90–158`; `07-regular.tex:511–641`. -/
def ChartFramedLeaf (G : PrimitiveFlagMap model C) (word : List (Fin a)) (array : PairedArray m n b) : Prop :=
  ∃ (E₀ : FlagChartExtension C) (V₀ : Set (Space k)), IsOpen V₀ ∧
    (∀ᶠ q in atTop, (fun j => C.reference q (Fin.natAdd n j)) ∈ V₀) ∧
    ∀ E : FlagChartExtension C, E.Inside E₀ →
    ∀ V : Set (Space k), IsOpen V → V ⊆ V₀ →
      (∀ᶠ q in atTop, (fun j => C.reference q (Fin.natAdd n j)) ∈ V) →
      ∃ Q : ChartFramePacket G word E V, Q.core.tree.array = array ∧
        (∀ t, Q.core.transitionDomains t = []) ∧ (∀ x, Q.core.labelDomains x = []) ∧
        (∀ u, Q.core.useDomains u = []) ∧ ChartPlans Q ∧ PlannedChartBounds Q

/-- Forgetting the two laws of the leaves, an array realized by primitive leaves in every chart frame inside an own one
is realized in every such chart frame. -/
theorem ChartFramedLeaf.chartFramed (h : ChartFramedLeaf G word array) : ChartFramed G word array := by
  obtain ⟨E₀, V₀, opened, tail, leaf⟩ := h
  refine ⟨E₀, V₀, opened, tail, fun E inside V hV sub hVref => ?_⟩
  obtain ⟨Q, harray, htrans, hlabels, huses, -, -⟩ := leaf E inside V hV sub hVref
  exact ⟨Q, harray, htrans, hlabels, huses⟩

/-- **A chart dispersal realizes its array by primitive leaves** in every chart frame inside its own, when its
restriction to each such frame can be chosen with the laws of a leaf.
Source: `04-calculus.tex:90–158`; `03-separation.tex:62–205`; `11-counting.tex:838–871`. -/
theorem ChartDispersal.chartFramedLeaf (X : ChartDispersal G word array E)
    (restricts : ∀ E' : FlagChartExtension C, E'.Inside E → ∀ V : Set (Space k), IsOpen V → V ⊆ X.freeDomain →
      (∀ᶠ q in atTop, (fun j => C.reference q (Fin.natAdd n j)) ∈ V) →
      ∃ Y : ChartDispersal G word array E', Y.freeDomain = V ∧ DispersalLeaf Y) :
    ChartFramedLeaf G word array := by
  refine ⟨E, X.freeDomain, X.freeDomain_open, X.reference_free, fun E' hE' V hVopen hV hVref => ?_⟩
  obtain ⟨Y, hY, leaf⟩ := restricts E' hE' V hVopen hV hVref
  subst hY
  obtain ⟨U, -, rest⟩ := leaf.exists_chartLeaf
  exact ⟨U, rest⟩

#print axioms chartPlans_iff_planLaws
#print axioms DispersalLeaf.exists_chartLeaf
#print axioms ChartFramedLeaf.chartFramed
#print axioms ChartDispersal.chartFramedLeaf

end Hilbert16.CleanRoom.JointGrowth
