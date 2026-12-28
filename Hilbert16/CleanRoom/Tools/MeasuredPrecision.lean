import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.DivisorSite
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CorrectedPrecision
import Hilbert16.CleanRoom.Tools.FixedThicknessCorrection
/-! # The prescribed measured powers at a smaller accuracy

A power-accurate record estimate continues to hold at every
smaller requested accuracy on the same actual power domain.
Only the accuracy changes; the full inverse and its profile
remain the same. Source: `05-elimination.tex:636–673,943–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r precision accuracy order : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E Y J D : Endpoint source} {C : Segment X I E} {L : Layout C e r}
  {ρ : ℕ → ℝ} {profile : Powers}

namespace Layout

theorem RecordError.weaken_precision {ref : ℕ → Space r}
    (h : L.RecordError ρ ref precision) (unit : ∀ᶠ i in atTop, 0≤ρ i ∧ ρ i≤1) (le : accuracy≤precision) :
    L.RecordError ρ ref accuracy := by
  obtain ⟨K,hK,ev⟩ := h
  refine ⟨K,hK,?_⟩
  filter_upwards [ev,unit] with a ha hu
  exact ha.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu.1 hu.2 le) hK.le)

theorem Bounds.weaken_precision (h : L.Bounds ρ order profile (some precision))
    (unit : ∀ᶠ i in atTop, 0≤ρ i ∧ ρ i≤1) (le : accuracy≤precision) :
    L.Bounds ρ order profile (some accuracy) := by
  obtain ⟨c,d,b,K,hc,hd,hb,hK,ev⟩ := h
  refine ⟨c,d,b,K,hc,hd,hb,hK,?_⟩
  filter_upwards [ev,unit] with a ha hu
  obtain ⟨source,inverse,forward,jac,norm,B,exactRecord⟩ := ha
  refine ⟨source,inverse,forward,jac,norm,B,fun q hq y hy => ?_⟩
  have eq := Option.some.inj hq
  rw [← eq]
  exact (exactRecord precision rfl y hy).trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu.1 hu.2 le) hK.le)

end Layout

namespace LiftRequest

variable {B : Segment Y J D} {M : Layout B e r} {R : LiftRequest X I M}
  {fixed : PrefixData J} {data : PrefixData I} {N trial : ℕ → ℕ} {replay : ℕ}

/-- The selected lift has the claimed weaker final correction
accuracy, retaining all its comparisons at the original replay
precision. -/
theorem FixedThicknessMember.weaken_accuracy (h : FixedThicknessMember R C L fixed data N trial order replay precision)
    (unit : ∀ᶠ i in atTop, R.ambientReferenceWidth (I.indexAt E C.earlier i)≤1)
    (le : accuracy≤precision) : FixedThicknessMember R C L fixed data N trial order replay accuracy := by
  obtain ⟨keep,correct,moderate,inv,bounds,records,compare,tubes,args,valid⟩ := h
  exact ⟨keep,correct.weaken_precision unit le,moderate,inv,bounds,records,compare,tubes,args,valid⟩

end LiftRequest

#print axioms Layout.RecordError.weaken_precision
#print axioms Layout.Bounds.weaken_precision
#print axioms LiftRequest.FixedThicknessMember.weaken_accuracy

end Hilbert16.CleanRoom
