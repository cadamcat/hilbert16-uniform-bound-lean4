import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BackgroundAnchor
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # A single finite request for the background derivatives

Use the family selected through a tail of the given regime. All
coordinate directions, including the free ones, are tested together.
Source: `04-calculus.tex:46–77,141–158,197–205,704–794`,
`05-elimination.tex:120–131`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Background

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

theorem finite_request (m n k : ℕ) (b : Space n) (order : ℕ) :
    ∃ R : PacketRequest m n k b, ∀ color : Fin order → ComplexDerivativeSlot (n+k),
      List.ofFn color ∈ R.derivatives := by
  classical
  let W := (Finset.univ : Finset (Fin order → ComplexDerivativeSlot (n+k))).image
    (fun color => List.ofFn color)
  let R : PacketRequest m n k b :=
    { (PacketRequest.nonempty m n k b).some with
      derivatives := W.biUnion fun w => w.sublists.toFinset
      derivatives_sublist := SublistClosed.biUnion_sublists W }
  refine ⟨R,fun color => ?_⟩
  exact Finset.mem_biUnion.mpr ⟨List.ofFn color,
    Finset.mem_image.mpr ⟨color,Finset.mem_univ _,rfl⟩,by simp⟩

theorem subsequence_bound (law : ComplexDatumLaw C)
    (B : PacketRegimeWitness C) (order : ℕ) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ M : ℝ, ∀ᶠ q in atTop, ∀ i,
      ‖iteratedFDeriv ℝ order (fun y => C.realBackgroundFunction y i) (B.point (s q))‖ ≤ M := by
  obtain ⟨R,paid⟩ := finite_request m n k b order
  let D := law.choose
  obtain ⟨N,T,same⟩ := packetRegime_targets_tail B (D.plan R).working
  obtain ⟨I,⟨U⟩,_⟩ := D.uniform_forward_anchors.produce R T
  obtain ⟨K,bound⟩ := U.background_jets
  refine ⟨fun q => I.subsequence q + N, fun _ _ h => Nat.add_lt_add_right (I.strictMono h) _,
    (2 * ((n+k : ℕ) : ℝ)) ^ order * (max K 0),?_⟩
  filter_upwards [anchor_ready I U.toUniformPacketBounds] with q ready i
  rw [← same]
  apply sampled_jet I q order (le_max_right K 0) i
  intro color
  have room := I.anchor_room q true
  rw [show T.firstBand = C.firstBand from Fin.ext (T.firstBand_zero.trans C.firstBand_zero.symm)] at room
  exact (bound q true C.firstBand i _ ((D.plan R).refines.2.2.1 (paid color)) _
    (real_below _ room) ready).trans (le_max_left K 0)

#print axioms finite_request
#print axioms subsequence_bound

end Hilbert16.CleanRoom.Background
