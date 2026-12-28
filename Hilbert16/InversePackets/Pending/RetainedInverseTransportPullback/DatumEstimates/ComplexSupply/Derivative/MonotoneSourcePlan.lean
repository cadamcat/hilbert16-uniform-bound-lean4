import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneRooms
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanItems
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanShape
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanUseCases
/-! # Source plans with monotone ordinary rooms

All finite source demands and exact truncations are kept. Only the bounded
ordinary refinement is selected by distance to the fixed source complement.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127,223–241.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Set Metric Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A fixed open neighborhood admitting the real ordinary arguments and
bounding the complex ordinary norm. -/
def derivativeSourceNeighborhood (C : PacketCore Tag F n b) : Set (ComplexSpace n) :=
  (fun z j => (z j).re) ⁻¹' C.ordinaryDomain ∩ ball (fun j => (b j : ℂ)) 1

theorem derivativeSourceNeighborhood_open (C : PacketCore Tag F n b) :
    IsOpen (derivativeSourceNeighborhood C) :=
  (C.ordinaryDomain_open.preimage
    (continuous_pi fun j => Complex.continuous_re.comp (continuous_apply j))).inter isOpen_ball

theorem derivativeSourceNeighborhood_contains (C : PacketCore Tag F n b) :
    (fun j => (b j : ℂ)) ∈ derivativeSourceNeighborhood C := by
  refine ⟨?_, mem_ball_self zero_lt_one⟩
  simpa only [Set.mem_preimage, Complex.ofReal_re] using C.ordinary_contains

/-- The full initial source plan with the same finite demands and a
monotone choice of its bounded ordinary room. -/
def derivativeMonotoneSourcePlan (C : PacketCore Tag F n b) (R : PacketRequest m n k b) :
    InitialSourcePlan C R := by
  let P := buildInitialSourcePlan C R
  let O := derivativeMonotoneRoom R.ordinary (derivativeSourceNeighborhood C)
    (derivativeSourceNeighborhood_open C) (derivativeSourceNeighborhood_contains C)
  have hO := derivativeMonotoneRoom_larger_subset R.ordinary (derivativeSourceNeighborhood C)
    (derivativeSourceNeighborhood_open C) (derivativeSourceNeighborhood_contains C)
  have hs : O.smaller ⊆ R.ordinary.smaller :=
    fun _ hx => (hO (O.closure_inside (subset_closure hx))).1
  have hl : O.larger ⊆ R.ordinary.larger :=
    fun _ hx => R.ordinary.closure_inside (subset_closure (hO hx).1)
  let W : PlannedPacketRequest C R := {
    P.toPlannedPacketRequest with
    working := { P.working with ordinary := O }
    refines := by
      rcases P.refines with ⟨ha, hj, hd, hu, hw, he, ht, hn, hjet, htaylor, hback, _, _, hreq⟩
      exact ⟨ha, hj, hd, hu, hw, he, ht, hn, hjet, htaylor, hback, hs, hl, hreq⟩ }
  let p : ComplexSpace n := fun j => (b j : ℂ)
  exact {
    P with
    toPlannedPacketRequest := W
    ordinary_range := fun _ hz => (hO hz).1
    ordinary_source := by
      intro t ht
      have h := (hO ht).2.1
      simpa only [Set.mem_preimage, Complex.ofReal_re] using h
    ordinary_unit_radius := fun _ hz => mem_ball.mp (hO hz).2.2
    normBound := ‖p‖ + 2
    normBound_positive := by positivity
    ordinary_bound := by
      intro z hz
      have hd : ‖z - p‖ < 1 := by
        simpa only [dist_eq_norm] using (mem_ball.mp (hO hz).2.2)
      calc
        ‖z‖ = ‖(z - p) + p‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - p‖ + ‖p‖ := norm_add_le _ _
        _ ≤ ‖p‖ + 2 := by linarith }

/-- The source plan changes no finite source labels or domain uses. -/
theorem derivativeMonotoneSourcePlan_demands (C : PacketCore Tag F n b)
    (R : PacketRequest m n k b) :
    (derivativeMonotoneSourcePlan C R).working.labels = (buildInitialSourcePlan C R).working.labels ∧
    (derivativeMonotoneSourcePlan C R).working.domainUses =
      (buildInitialSourcePlan C R).working.domainUses ∧
    (derivativeMonotoneSourcePlan C R).working.NumericalControlsSame R := by
  exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Ordinary boxes of the actual full source plan nest under request
refinement, before any test family is chosen. -/
theorem derivativeMonotoneSourcePlan_ordinary_mono (C : PacketCore Tag F n b)
    {R Q : PacketRequest m n k b} (h : R.Refines Q) :
    (derivativeMonotoneSourcePlan C Q).working.ordinary.smaller ⊆
      (derivativeMonotoneSourcePlan C R).working.ordinary.smaller ∧
    (derivativeMonotoneSourcePlan C Q).working.ordinary.larger ⊆
      (derivativeMonotoneSourcePlan C R).working.ordinary.larger := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, hs, _, _⟩
  exact derivativeMonotoneRoom_mono R.ordinary Q.ordinary (derivativeSourceNeighborhood C)
    (derivativeSourceNeighborhood_open C) (derivativeSourceNeighborhood_contains C) hs

/-- Full source requests vary monotonically with their requested items.
The actual initial planner retains fringe children as owning uses.
Source: 03-separation.tex:91–147; 04-calculus.tex:101–158. -/
theorem derivativeMonotoneSourcePlan_refines (C : PacketCore Tag F n b)
    {R Q : PacketRequest m n k b} (h : R.Refines Q) :
    (derivativeMonotoneSourcePlan C R).working.Refines
      (derivativeMonotoneSourcePlan C Q).working := by
  have rooms := derivativeMonotoneSourcePlan_ordinary_mono C h
  obtain ⟨labels, joins, words, uses, side, epsilon, transitions, normals, jet, taylor, back,
    _, _, requirements⟩ := h
  refine ⟨?_, joins, words, ?_, side, epsilon, transitions, normals, jet, taylor, back,
    rooms.1, rooms.2, requirements⟩
  · intro l listed
    apply (mem_buildInitialSourcePlan_labels C Q l).mpr
    rcases (mem_buildInitialSourcePlan_labels C R l).mp listed with (old | zero) | ⟨t, asked, parent⟩
    · exact Or.inl (Or.inl (labels old))
    · exact Or.inl (Or.inr zero)
    · exact Or.inr ⟨t, transitions t asked, parent⟩
  · intro u used
    apply (mem_buildInitialSourcePlan_domainUses C Q u).mpr
    rcases (mem_buildInitialSourcePlan_domainUses C R u).mp used with
        (requested | band) | zero | ⟨t, asked, occurrence⟩
    · exact Or.inl (Or.inl (uses u requested))
    · obtain ⟨key, listed, item⟩ := List.mem_flatMap.mp band
      exact Or.inl (Or.inr (List.mem_flatMap.mpr ⟨key, Finset.mem_toList.mpr
        (labels (Finset.mem_toList.mp listed)), item⟩))
    · exact Or.inr (Or.inl zero)
    · exact Or.inr (Or.inr ⟨t, transitions t asked, occurrence⟩)

/-- The selected earlier overlay carries the finite shape of its preceding
source plan. Reapplying that plan keeps the same lists. -/
theorem derivativeMonotoneSourcePlan_overlay_sameShape (C : PacketCore Tag F n b)
    (R Q : PacketRequest m n k b) (weight : ℝ) :
    let source := (derivativeMonotoneSourcePlan C R).working
    (derivativeMonotoneSourcePlan C ((source.raiseSideWeight weight).overlay Q)).working.SameGrowthShape
      (source.raiseSideWeight weight) := by
  let source := (derivativeMonotoneSourcePlan C R).working
  have same : ((source.raiseSideWeight weight).overlay Q).SameGrowthShape
      (buildInitialSourcePlan C R).working := ⟨rfl, rfl, rfl, rfl⟩
  have twice := buildInitialSourcePlan_items_idempotent C R
  obtain ⟨labels, uses, transitions, words⟩ := buildInitialSourcePlan_sameShape C same
  exact ⟨labels.trans twice.1, uses.trans twice.2, transitions, words⟩

#print axioms derivativeMonotoneSourcePlan_refines
#print axioms derivativeMonotoneSourcePlan_overlay_sameShape

end Hilbert16.InversePackets.DatumEstimates
