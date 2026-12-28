import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Pending.PacketTail
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.Pending.TailBoundsRestrict
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.TailWindow
/-! # Exact source factors of the packet's literal root-tail bounds -/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Unfold the exported literal bound constructor. For each tail source,
use the original raw packet index with the same member/sign/band/word/direction
and list index. All source fields and metadata are copied. Readiness is the
original threshold, so activity follows from the same room and nonzero value.
Source: 03-separation.tex:174–204; 04-calculus.tex:95–127,356–402. -/
theorem packetTailBounds_factor_output {C : PacketCore Tag F n b} {hm : 0 < m}
    {R W : PacketRequest m n k b}
    (hW : (tailRequested (⟨0, hm⟩ : Fin m) 0 R).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E) :
    TailSourceFactorOutput B (packetTailBoundsOfBase hW A E B).toTailLabelBoundsOn 1 ∧
      (packetTailBoundsOfBase hW A E B).sourcePrecision = B.sourcePrecision ∧
      (packetTailBoundsOfBase hW A E B).lossFactor = 1 ∧
      (packetTailBoundsOfBase hW A E B).lossOffset = 0 := by
  have back : R.backstep ≤ W.backstep := hW.2.2.2.2.2.2.2.2.2.2.1
  have orig (i : ι) := (A.test i).ownerRegion_onTail_subset
    ((A.test i).tailRoom_of_backstep (S := tailRequested ⟨0, hm⟩ 0 R) back)
  unfold packetTailBoundsOfBase
  refine ⟨{
    factor_nonnegative := zero_le_one
    common_precision := by
      rw [one_mul]
      exact le_rfl
    reserve_dominates := by
      refine ⟨B.joinReserve, le_rfl, B.joinReserve_lt_one, ?_⟩
      intro i sign j α ha word hw direction q node hnode
      refine ⟨⟨i, sign, j, .raw sign ⟨j.castSucc, α⟩,
        Or.inl ⟨α, rfl, tail_requested_inclusion hW.1 hW.2.2.2.1 ha⟩, word,
        hW.2.2.1 hw, direction, q⟩, hnode, rfl, rfl, rfl, ?_, le_rfl⟩
      intro z hz
      exact ⟨⟨⟨orig i sign j .band hz.1.1.1, (sub_le_sub_left back _).trans hz.1.1.2.1, hz.1.1.2.2⟩,
        tail_demand_inclusion (T := A.test i) hW.1 hW.2.2.2.1
          (PacketTest.mainDemandAt_mono (orig i) hz.1.2)⟩, hz.2⟩
    sources_retained := ?_ }, rfl, rfl, rfl⟩
  intro i sign j α ha word hw direction q
  refine ⟨{
    member := i
    sign := sign
    band := j
    atom := PacketAtom.raw sign ⟨j.castSucc, α⟩
    requested := Or.inl ⟨α, rfl, tail_requested_inclusion hW.1 hW.2.2.2.1 ha⟩
    word := word
    word_requested := hW.2.2.1 hw
    direction := direction
    index := q }, rfl, rfl, rfl, HEq.rfl, rfl, ?_, ?_, ?_⟩
  · rw [one_mul]
    exact le_rfl
  · rw [one_mul]
    exact le_rfl
  · intro z hz
    exact ⟨⟨⟨orig i sign j .band hz.1.1.1, (sub_le_sub_left back _).trans hz.1.1.2.1, hz.1.1.2.2⟩,
      tail_demand_inclusion (T := A.test i) hW.1 hW.2.2.2.1
          (PacketTest.mainDemandAt_mono (orig i) hz.1.2)⟩, hz.2⟩

end Hilbert16.IndependentDerivatives
