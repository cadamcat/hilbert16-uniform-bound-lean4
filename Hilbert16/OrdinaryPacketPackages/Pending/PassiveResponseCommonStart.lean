import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Common starts of response families -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

private lemma atHeight_re (sign : Bool) (u v : ℝ) : (atHeight sign u v).re = u := by
  simp [atHeight]

private lemma signedHeight_atHeight (sign : Bool) (u v : ℝ) :
    signedHeight sign (atHeight sign u v) = v := by
  cases sign <;> simp [signedHeight, atHeight, lateralSign]

/-- A vertical slice through a room is exactly the room's named interval. -/
private lemma atHeight_mem_domain_iff {sign : Bool} (room : BandRoom sign) (u v : ℝ) :
    atHeight sign u v ∈ room.domain ↔
      room.start < u ∧ room.lower u < v ∧ v < room.upper u := by
  simp only [BandRoom.domain, Set.mem_ofPred_eq, atHeight_re, signedHeight_atHeight]

/-- A room whose domain lies inside another room starts no earlier: a point of
the smaller room strictly to the left of the larger room's start would have to
lie in the larger domain. -/
private lemma bandRoom_start_le_of_domain_subset {sign : Bool} {A B : BandRoom sign}
    (h : A.domain ⊆ B.domain) : B.start ≤ A.start := by
  by_contra hle
  rw [not_le] at hle
  obtain ⟨u, huA, huB⟩ : ∃ u : ℝ, A.start < u ∧ u < B.start :=
    ⟨(A.start + B.start) / 2, by linarith, by linarith⟩
  obtain ⟨h1, h2, h3⟩ := A.ordered u huA
  have hc := A.collar_positive u huA
  have hs := A.side_positive u huA
  have hz : atHeight sign u ((A.lower u + A.upper u) / 2) ∈ A.domain :=
    (atHeight_mem_domain_iff A u _).mpr ⟨huA, by linarith, by linarith⟩
  have hzB := h hz
  simp only [BandRoom.domain, Set.mem_ofPred_eq, atHeight_re] at hzB
  linarith [hzB.1]

/- Sketch. Use the band j := C.firstBand and sign true. Both commonStarts are
room starts (common_start). If the response room started earlier, pick u
strictly between the two starts and the point of height (lower u + upper u)/2
over u (BandRoom.ordered); it lies in the response room, hence by
domain_subset in the old room, so the old start is < u: contradiction. Same
argument as the private bandRoom_start_le_of_domain_subset in
Blueprint/Pending/AngularControlsDomainRestriction.lean. -/
/-- A response family's rooms lie in the old rooms, so its common angular
start is no earlier than the old one.
Source: 03-separation.tex:78–112; 04-calculus.tex:93–96,108–122. -/
theorem flagPacketResponse_commonStart_le {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
    (O : FlagPacketResponse A seed) (i : ι) :
    (A.test i).geometry.commonStart ≤ (O.family.test i).geometry.commonStart := by
  rw [← (A.test i).geometry.common_start true C.firstBand,
      ← (O.family.test i).geometry.common_start true C.firstBand]
  exact bandRoom_start_le_of_domain_subset (O.domain_subset i true C.firstBand)

end Hilbert16.OrdinaryPacketPackages
