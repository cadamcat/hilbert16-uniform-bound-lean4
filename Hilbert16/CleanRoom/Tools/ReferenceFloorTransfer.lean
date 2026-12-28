import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.PhysicalFloor
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.CorrectedReferenceWidth
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! The numerical comparison of a floor plan uses the reference
records of its own extension. A vanishing correction alone does
not transfer the comparison to different reference records. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set Real Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open CorrectedReferenceWidth

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I V : Endpoint source} {R : FloorPlan I} {B : Segment X I V}

/-- The same plan, if it realizes the old reference monomial
exactly, cannot realize the corrected reference monomial in the
saturated example. The additional primitive-test receipt does not
alter either numerical comparison in `Realizes`. -/
theorem not_realizes_corrected_reference
    (eq : ∀ a, R.value a = (numerical oldFlag).value (B.clock (R.extension.subsequence a))) :
    R.Realizes B (numerical oldFlag) ∧ ¬ R.Realizes B (numerical newFlag) := by
  have sub : StrictMono (B.clock ∘ R.extension.subsequence) := B.clock_strict.comp R.extension.strictMono
  constructor
  · refine ⟨((numerical oldFlag).tends_zero.comp sub.tendsto_atTop).congr (fun a => (eq a).symm),
      1,1,one_pos,one_pos,Eventually.of_forall fun a => ?_⟩
    simp [eq]
  · intro h
    obtain ⟨c,K,hc,hK,tail⟩ := h.2
    apply corrected_reference_not_comparable
    refine ⟨B.clock ∘ R.extension.subsequence, 1 / K, 1 / c, by exact sub,
      one_div_pos.mpr hK, one_div_pos.mpr hc, ?_⟩
    filter_upwards [tail] with a ha
    dsimp only [Function.comp_apply]
    rw [eq] at ha
    refine ⟨?_, ?_⟩
    · rw [one_div, inv_mul_le_iff₀ hK]
      exact ha.2
    · rw [one_div, le_inv_mul_iff₀ hc]
      exact ha.1

#print axioms not_realizes_corrected_reference

end Hilbert16.CleanRoom.FloorPlan
