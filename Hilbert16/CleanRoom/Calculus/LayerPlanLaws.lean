import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate
import Hilbert16.OneRateLayers.Pending.LiftCoherence
/-! # The request plans of a layer jet read no angle

The plan of a finite request of a one-rate layer jet keeps every angle of the request. Two requests which agree before
the ceiling of their angles (they differ at most in the angles, the side weight and the backstep) have plans which agree
before the ceiling. The jet order of a plan is that of its request, and its Taylor order is that of its request or one.
The core of a layer jet has coherence order zero for every family of plans. The truncations of every plan are the
source truncations of the request's transitions, the same for every request.
Source: `03-separation.tex:91–112,191–204`; `04-calculus.tex:34–43,78–88,223–241`; `07-regular.tex:568–600`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The plan of a request keeps every angle of the request. -/
theorem layerRequestPlan_angles (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) (Q : PacketRequest m n k b) :
    (layerRequestPlan X C hC A word Q).working.maximumJoinEpsilon = Q.maximumJoinEpsilon :=
  rfl

/-- The plan of a request keeps its jet order. -/
theorem layerRequestPlan_jetOrder (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) (Q : PacketRequest m n k b) :
    (layerRequestPlan X C hC A word Q).working.jetOrder = Q.jetOrder :=
  rfl

/-- The plan of a request raises its Taylor order to one at most. -/
theorem layerRequestPlan_taylorOrder_eq (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) (Q : PacketRequest m n k b) :
    (layerRequestPlan X C hC A word Q).working.taylorOrder = max Q.taylorOrder 1 :=
  rfl

/-- The orders of a plan are bounded by those of its request and one. -/
theorem layerRequestPlan_orders_le (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) (Q : PacketRequest m n k b) {T : ℕ}
    (jet : Q.jetOrder ≤ T) (taylor : Q.taylorOrder ≤ T) :
    (layerRequestPlan X C hC A word Q).working.jetOrder ≤ max T 1 ∧
      (layerRequestPlan X C hC A word Q).working.taylorOrder ≤ max T 1 := by
  rw [layerRequestPlan_jetOrder, layerRequestPlan_taylorOrder_eq]
  exact ⟨jet.trans (le_max_left _ _), max_le_max taylor le_rfl⟩

/-- The plan reads no angle, side weight or backstep of its request before the ceiling: plans of requests which agree
before the ceiling agree before the ceiling. Source: `03-separation.tex:91–112,191–204`; `04-calculus.tex:34–43`. -/
theorem layerRequestPlan_before (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) {Q Q' : PacketRequest m n k b}
    (h : Q.SameBeforeCeiling Q') :
    (layerRequestPlan X C hC A word Q).working.SameBeforeCeiling (layerRequestPlan X C hC A word Q').working := by
  cases Q
  cases Q'
  obtain ⟨labels, joins, uses, words, transitions, normalizations, jet, taylor, buffers, safe, collar, room, named⟩ := h
  dsimp only at labels joins uses words transitions normalizations jet taylor buffers safe collar room named
  subst labels joins uses words transitions normalizations jet taylor buffers safe collar room named
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The core of a layer jet has coherence order zero for every family of plans: its primitive lift is its determination.
Source: `04-calculus.tex:223–241`. -/
theorem layerCore_coherence (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (plan : ∀ Q : PacketRequest m n k b, PlannedPacketRequest (layerCore X C hC A word) Q) :
    PacketCoherence (layerCore X C hC A word) 0 plan :=
  packetCoherence_of_injective_lift _ (fun _ _ h => h) plan

/-- The truncation of a transition in the plan of any request is its source truncation. -/
theorem layerRequestPlan_truncation (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) (Q : PacketRequest m n k b)
    (t : TransitionRequest m) (ht : t ∈ (layerRequestPlan X C hC A word Q).working.transitions) :
    (layerRequestPlan X C hC A word Q).truncation t ht =
      sourcePrefixTruncation (layerCore X C hC A word).tree t.sign t.band t.prefixValues t.budget :=
  rfl

/-- The background truncation of a transition in the plan of any request is its source truncation at the zero
prefix. -/
theorem layerRequestPlan_backgroundTruncation (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) (Q : PacketRequest m n k b)
    (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m)
    (ht : t ∈ (layerRequestPlan X C hC A word Q).working.transitions) (matchAt : t.Matches sign j 0) :
    (layerRequestPlan X C hC A word Q).backgroundTruncation l sign j t ht matchAt =
      sourcePrefixTruncation ((layerCore X C hC A word).backgroundAtlas l).tree sign j 0 t.budget :=
  rfl

#print axioms layerRequestPlan_angles
#print axioms layerRequestPlan_orders_le
#print axioms layerRequestPlan_before
#print axioms layerCore_coherence
#print axioms layerRequestPlan_truncation
#print axioms layerRequestPlan_backgroundTruncation
#print axioms layer_overlayColumnBounds_planned
#print axioms layer_chartColumnBounds_planned

end Hilbert16.OneRateLayers
