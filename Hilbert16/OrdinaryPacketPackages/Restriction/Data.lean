import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.CertifiedBackgroundTransport
import Hilbert16.Blueprint.FlagCalculus.PlannedPacketEstimates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketNonvacuity
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryAnchorProfileTransport
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Pending.RestrictedForwardFamilies
import Hilbert16.OrdinaryPacketPackages.Restriction.Availability
import Hilbert16.OrdinaryPacketPackages.Restriction.Bounds
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.OrdinaryPacketPackages.Restriction.Evaluation
/-!
# Packet data of a restricted core: anchor production, regime and data
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

namespace ProductRoom

variable (D : ProductRoom C)

variable (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R)

/-- Growth extensions of a request are growth extensions of its cut. -/
theorem growthExtension_cut {L R : PacketRequest m n k b} (h : L.GrowthExtension R) :
    L.GrowthExtension (D.cut R) where
  refines := packetRequest_refines_trans h.refines (D.refines_cut R)
  retainedJoins := h.retainedJoins
  derivatives := h.derivatives
  maximumJoinEpsilon := h.maximumJoinEpsilon
  normalizations := h.normalizations
  jetOrder := h.jetOrder
  taylorOrder := h.taylorOrder
  backstep := h.backstep
  angularBufferPowers := h.angularBufferPowers
  safeIntervalLength := h.safeIntervalLength
  collarWindowConstant := h.collarWindowConstant

/-- Forward anchor production of the old core restricts. -/
def restrictedForward {V : PacketAvailability C plan} (U : UniformForwardAnchorProduction C plan V)
    (W : PacketRegimeWitness D.core) :
    UniformForwardAnchorProduction D.core (D.restrictedPlan plan) (D.restrictedAvailability plan V) where
  targets R := W.targets_nonempty _
  growthBound := U.growthBound
  growthBound_sameShape := U.growthBound_sameShape
  rateConstant := U.rateConstant
  rateConstant_positive := U.rateConstant_positive
  certified := U.TransportCertificate (V' := D.restrictedAvailability plan V) id U.rateConstant
    U.growthBound
  certified_background := U.transport_certifiedBackground (V' := D.restrictedAvailability plan V)
    rfl id U.rateConstant U.growthBound fun _ => rfl
  certified_background_later := U.transport_certifiedBackground_later (V' := D.restrictedAvailability plan V)
    rfl id U.growthBound (fun _ => rfl) fun _ _ fit => fit
  certified_growth := fun _ _ h => h.2
  forward_families := D.restricted_forwardFamilies plan U
  produce := by
    intro R T
    obtain ⟨I, ⟨hB⟩, ⟨hG⟩, hF, hrate, hgrowth, history, hh⟩ :=
      U.produce (D.cut R) (D.ofTargets T)
    refine ⟨D.toTests I, ⟨D.toDifferentiatedBounds hB⟩, ⟨D.toGeometry hG⟩, hF, hrate,
      fun L hL => D.toLabelGrowth (hgrowth L (D.growthExtension_cut hL)), history, ?_⟩
    intro q
    obtain ⟨h1, h2, h3, h4⟩ := hh q
    exact ⟨h1, h2, h3, fun L hL => D.toLabelGrowth (h4 L (D.growthExtension_cut hL))⟩
  next_growth h R' hr words L hL := D.toLabelGrowth (U.next_growth h R' hr words L hL)
  subspace_produce := by
    intro p M R T hT
    obtain ⟨I, ⟨profile⟩, hI, ⟨hB⟩, ⟨hG⟩, hF, hrate, hgrowth, history, hh⟩ :=
      U.subspace_produce p M (D.cut R) (D.ofTargets T) hT
    refine ⟨D.toTests I,
      ordinaryAnchorProfileData_transport I (D.toTests I) profile rfl rfl
        (fun _ _ _ => Set.Subset.rfl) (fun _ => le_rfl) (fun _ => rfl)
        (fun _ => le_rfl) profile.values,
      hI, ⟨D.toDifferentiatedBounds hB⟩, ⟨D.toGeometry hG⟩, hF, hrate,
      fun L hL => D.toLabelGrowth (hgrowth L (D.growthExtension_cut hL)), history, ?_⟩
    intro q
    obtain ⟨h1, h2, h3, h4⟩ := hh q
    exact ⟨h1, h2, h3, fun L hL => D.toLabelGrowth (h4 L (D.growthExtension_cut hL))⟩

/-- The tail of a regime sequence inside the product room is a regime witness of
the restricted core. -/
theorem exists_regime (A : PacketRegimeWitness C)
    (htail : ∀ᶠ q in atTop, (fun j => A.point q (Fin.natAdd n j)) ∈ D.free) :
    Nonempty (PacketRegimeWitness D.core) := by
  have hord : ∀ᶠ q in atTop, (fun j => A.point q (Fin.castAdd k j)) ∈ D.ordinary :=
    A.ordinary_converges.eventually (D.ordinary_open.mem_nhds D.ordinary_contains)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hord.and htail)
  have hmem : ∀ q, A.point (q + N) ∈ D.real := fun q => hN (q + N) (by omega)
  have htend : Tendsto (fun q : ℕ => q + N) atTop atTop :=
    tendsto_atTop.mpr fun Q => eventually_atTop.mpr ⟨Q, fun q hq => by omega⟩
  exact ⟨{
    point := fun q => A.point (q + N)
    admissible := hmem
    ordinary_converges := A.ordinary_converges.comp htend
    flag := A.flag.tail N
    flag_saturated := A.flag_saturated.tail N
    flag_scale := fun q i => A.flag_scale (q + N) i
    flag_background := fun q i => A.flag_background (q + N) i }⟩

/-- Full packet data of the restricted core. -/
def restrictedData (P : PacketData C) (W : PacketRegimeWitness D.core) : PacketData D.core where
  regime := W
  plan := D.restrictedPlan P.plan
  familyRooms := fun R ι A => P.familyRooms (D.cut R) ι A
  carrier := P.carrier.transfer _ D.core_real_subset (fun _ _ => rfl) fun _ _ => rfl
  familyReserve R := P.familyReserve (D.cut R)
  familyReserve_nonnegative R := P.familyReserve_nonnegative (D.cut R)
  familyRooms_angular R ι A admission E :=
    P.familyRooms_angular (D.cut R) ι A admission (fun i => D.ofFlagEval (E i))
  coherenceOrder := P.coherenceOrder
  coherence := D.restrictedCoherence P.plan P.coherence
  availability := D.restrictedAvailability P.plan P.availability
  uniform_forward_anchors := D.restrictedForward P.plan P.uniform_forward_anchors W
  ordinary_room := fun R t ht => D.mem_ordinary_of_cut
    ((P.plan (D.cut R)).refines.2.2.2.2.2.2.2.2.2.2.2.2.1 ht)
  independent_tests := by
    intro R T
    obtain ⟨I⟩ := P.independent_tests (D.cut R) (D.ofTargets T)
    exact ⟨D.toTests I⟩
  planned_response := fun R ι A hA hr E =>
    let Rs := P.planned_response (D.cut R) ι A hA hr (fun i => D.ofFlagEval (E i))
    { family := Rs.family
      evaluation := fun i => D.toEval (Rs.evaluation i)
      bounds := D.toDifferentiatedBounds Rs.bounds
      same_inputs := Rs.same_inputs
      domain_subset := Rs.domain_subset
      side_weight := Rs.side_weight
      side_power := Rs.side_power
      epsilon := Rs.epsilon
      contours := Rs.contours
      side_defining := Rs.side_defining
      cutoff_overlap := Rs.cutoff_overlap
      threshold := Rs.threshold
      threshold_expressions := Rs.threshold_expressions
      seed_coverage := Rs.seed_coverage
      retained_threshold_expressions := Rs.retained_threshold_expressions
      family_threshold_expressions := Rs.family_threshold_expressions
      family_ready := Rs.family_ready
      family_logarithm := Rs.family_logarithm
      full_forward_ray := Rs.full_forward_ray
      lifts := Rs.lifts }
  planned_transition := fun R ι A hA hr E t ht =>
    P.planned_transition (D.cut R) ι A hA hr (fun i => D.ofFlagEval (E i)) t ht
  planned_background := fun R ι A hA hr E l sign j t ht =>
    P.planned_background (D.cut R) ι A hA hr (fun i => D.ofFlagEval (E i)) l sign j t ht
  planned_growth := fun R ι A hA hr E L hL =>
    D.toLabelGrowth (P.planned_growth (D.cut R) ι A hA hr (fun i => D.ofFlagEval (E i)) L
      (D.growthExtension_cut hL))

/-- Planned estimates of the old data restrict. -/
theorem restrictedPlanned {P : PacketData C} (W : PacketRegimeWitness D.core)
    (h : PlannedPacketEstimates P) : Nonempty (PlannedPacketEstimates (D.restrictedData P W)) := by
  refine ⟨{
    response := fun R ι A hA E => ?_
    transition := fun R ι A hA E t ht => ?_
    background := fun R ι A hA E l sign j t ht => ?_ }⟩
  · let Rs := h.response (D.cut R) ι A hA (fun i => D.ofFlagEval (E i))
    exact {
      family := Rs.family
      evaluation := fun i => D.toEval (Rs.evaluation i)
      bounds := D.toDifferentiatedBounds Rs.bounds
      same_inputs := Rs.same_inputs
      domain_subset := Rs.domain_subset
      side_weight := Rs.side_weight
      side_power := Rs.side_power
      epsilon := Rs.epsilon
      contours := Rs.contours
      side_defining := Rs.side_defining
      cutoff_overlap := Rs.cutoff_overlap
      threshold := Rs.threshold
      threshold_expressions := Rs.threshold_expressions
      seed_coverage := Rs.seed_coverage
      retained_threshold_expressions := Rs.retained_threshold_expressions
      family_threshold_expressions := Rs.family_threshold_expressions
      family_ready := Rs.family_ready
      family_logarithm := Rs.family_logarithm
      full_forward_ray := Rs.full_forward_ray
      lifts := Rs.lifts }
  · exact h.transition (D.cut R) ι A hA (fun i => D.ofFlagEval (E i)) t ht
  · exact h.background (D.cut R) ι A hA (fun i => D.ofFlagEval (E i)) l sign j t ht

end ProductRoom

end Hilbert16.OrdinaryPacketPackages
