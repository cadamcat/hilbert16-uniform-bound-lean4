import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Common angular controls under family transport -/

noncomputable section

namespace Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} {n n' : ℕ} {b : Space n} {b' : Space n'}
  {R : PacketRequest m n k b} {R' : PacketRequest m n' k b'} {ι : Type}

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

/-- Smaller nonempty angular bands retain the old anchor-relative floor.
BandRoom.ordered gives a point between lower and upper at every u after its
start. Domain inclusion therefore forces old.start <= new.start, by choosing
u strictly between the starts if the inequality failed. Copy the old floor
using path equality; use the supplied common exponent bound.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
theorem angularControls_domainRestriction
    (tests : ι → PacketTest F n b R) (tests' : ι → PacketTest F n' b' R')
    (control : PacketFamilyAngularControls tests)
    (path : ∀ i, (tests' i).path = (tests i).path)
    (domains : ∀ i sign j, ((tests' i).geometry.room sign j).domain ⊆
      ((tests i).geometry.room sign j).domain)
    (power : ℕ) (power_bound : ∀ i, (tests' i).geometry.polylogPower ≤ power)
    (buffer : ℕ) (buffer_bound : ∀ i, (tests' i).geometry.bufferPower ≤ buffer) :
    Nonempty (PacketFamilyAngularControls tests') := by
  refine ⟨{
    startFloor := control.startFloor
    start_floor := ?_
    polylogBound := power
    polylog_bound := power_bound
    bufferBound := buffer
    buffer_bound := buffer_bound
  }⟩
  intro i sign j hj
  have hstart := bandRoom_start_le_of_domain_subset (domains i sign j)
  calc
    (tests' i).path.anchor - control.startFloor =
        (tests i).path.anchor - control.startFloor := by rw [path i]
    _ ≤ ((tests i).geometry.room sign j).start := control.start_floor i sign j hj
    _ ≤ ((tests' i).geometry.room sign j).start := hstart

end Hilbert16.Blueprint
