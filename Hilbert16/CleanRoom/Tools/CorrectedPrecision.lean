import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.ReplayLayout
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # The prescribed corrected member at a smaller accuracy

A correction performed to the larger lower-member and replay
precision supplies the same actual correction at every smaller
requested accuracy. All charts, clocks and the prescribed source
and image balls remain the same. Source: `05-elimination.tex:943–968`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r e' r' : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D E : Endpoint source} {C : Segment Y J D} {L : Layout C e r}
  {R : LiftRequest X I L} {V : Segment X I E} {M : Layout V e' r'}
  {ρ : ℕ → ℝ} {old new : Powers} {precision accuracy : ℕ}

/-- The same actual correction satisfies a weaker accuracy,
with the powers and comparison balls kept fixed. -/
theorem Corrected.weaken_precision (h : R.Corrected M ρ old new precision)
    (unit : ∀ᶠ i in atTop, ρ (I.indexAt E V.earlier i) ≤ 1) (le : accuracy ≤ precision) :
    R.Corrected M ρ old new accuracy := by
  obtain ⟨valid,time,p,K,kept,retain,hK,accurate⟩ := h
  have tick : ∀ a, I.indexAt E V.earlier a = R.referenceIndex (time a) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,indices⟩ := kept
    exact indices
  refine ⟨valid,time,p,K,kept,retain,hK,fun c hc => ?_⟩
  filter_upwards [accurate c hc,unit] with a ha hu
  obtain ⟨pos,dom,lower,reading,fixed,source,image,source',image',err,linear,move,move',record,record',last⟩ := ha
  have small : ρ (R.referenceIndex (time a)) ≤ 1 := by rwa [tick a] at hu
  have cost := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one pos.le small le) hK.le
  exact ⟨pos,dom,lower,reading,fixed,source,image,source',image',err.trans cost,linear,move.trans cost,
    move'.trans cost,record.trans cost,record'.trans cost,last.trans cost⟩

#print axioms Corrected.weaken_precision

end Hilbert16.CleanRoom.LiftRequest
