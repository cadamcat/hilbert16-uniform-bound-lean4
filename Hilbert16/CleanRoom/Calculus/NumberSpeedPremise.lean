import Hilbert16.PackageProofs.SourceEnvelope.Top.CutoffEnvelope
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.CleanRoom.Calculus.NumberZeroUpgradeBound
/-! # The speed number of the relative gaps

A record of the relative gap speed (`GapSpeedBelow`): on every member, past a level `L₀` of the next reference
logarithm and of the gap, the relative speed of the gap between two adjacent bands is at most `N` times the next rate.
For a datum it is asked of every selected history family at the datum's rate constant (`DatumGapSpeed`), a named premise
whose producer is the explicit rules of the paths. The upgrade of a selected zero subtree at a precision fixed by numbers
reads it in this form. Source: `02-flags.tex:280–502`; `03-separation.tex:617–760`. -/

open Set Hilbert16.Blueprint Hilbert16.Separation
open scoped BigOperators

namespace Hilbert16.CleanRoom

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- The relative gap speed of the members is at most `N` times the next rate past the level `L₀` of the next reference
logarithm and of the gap. -/
def GapSpeedBelow {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) (N L₀ : ℝ) : Prop :=
  ∀ i (j : Fin m) (hj : j.val + 1 < m) u, (A.test i).geometry.commonStart < u →
    L₀ ≤ (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u →
    L₀ ≤ (A.test i).path.referenceLog j u - (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u →
    ((A.test i).path.rate j u - (A.test i).path.rate ⟨j.val + 1, hj⟩ u) /
        ((A.test i).path.referenceLog j u - (A.test i).path.referenceLog ⟨j.val + 1, hj⟩ u) ≤
      N * (A.test i).path.rate ⟨j.val + 1, hj⟩ u

end Hilbert16.CleanRoom
