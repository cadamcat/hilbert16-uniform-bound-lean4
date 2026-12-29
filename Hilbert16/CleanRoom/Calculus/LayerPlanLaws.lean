import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.Pending.LayerColumnCertificate
import Hilbert16.CleanRoom.Calculus.RequestCeiling
/-! # The request plans of a layer jet read no angle

The plan of a finite request of a one-rate layer jet keeps every angle of the request. Two requests which agree before
the ceiling of their angles (they differ at most in the angles, the side weight and the backstep) have plans which agree
before the ceiling. The jet order of a plan is that of its request, and its Taylor order is that of its request or one.
The core of a layer jet has coherence order zero for every family of plans. The truncations of every plan are the
source truncations of the request's transitions, the same for every request.
Source: `03-separation.tex:91–112,191–204`; `04-calculus.tex:34–43,78–88,223–241`; `07-regular.tex:568–600`. -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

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

end Hilbert16.OneRateLayers
