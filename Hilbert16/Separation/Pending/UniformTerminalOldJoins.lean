import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TerminalOldJoinDecay
import Hilbert16.Separation.FamilyCoupling
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.TerminalRequestAt
import Hilbert16.Separation.UniformFamilies
/-!
# Join errors of the family-level terminal coupling

At every join `j` below the last band, the difference of adjacent pieces of every member's coupling
on the terminal successor family is the parent's join difference on the same path, transported to the
successor state; it is `O(exp (−c V_j))` with one constant and one precision at every point ready for
any threshold above one gated threshold.
Source: 03-separation.tex:270–294,1118–1147,1336–1427.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Fix the actual pieces of the successor before the common comparison
threshold. Every later threshold retains the same join estimate.
Source: 03-separation.tex:91–147,270–294,1065–1136,1335–1394. -/
theorem exists_uniform_terminal_old_joins {D : PacketData C} {ell : Space m}
    (P : UniformPrefixFamily D (packetLastBand C) ell)
    {R'' : PacketRequest m n k b} (S : ControlledHistoryFamily D R'')
    {shift : ℝ}
    (hrel : P.source.Successor shift S) (hexpr : ExpressionsKept P.source.family S.family)
    (raw : ∀ sign (j : Fin m), j ≤ packetLastBand C → (sign, ⟨j.castSucc, prefixCoefficients ell j⟩) ∈ R''.labels)
    (piece : ∀ q sign (j : Fin m), j ≤ packetLastBand C → FormulaEvaluation (S.evaluation q)
      (coupledFormula sign j (packetLastBand C) ell)
      (((S.family.test q).geometry.room sign j).domain ∩
        (S.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩)) :
    ∃ H₀ : RateThreshold m, familyGate S.family H₀ ∧ ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∀ H : RateThreshold m, ThresholdAbove S.family H H₀ →
      ∀ q sign (j : Fin m)
        (hj : j < packetLastBand C) (z : ℂ),
        z ∈ ((S.family.test q).geometry.room sign j).collar →
        H.Ready (S.family.test q).path z.re →
        ‖(piece q sign j hj.le).jet [] z -
            (piece q sign ⟨j.val + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hj) (packetLastBand C).isLt⟩
              (by change j.val + 1 ≤ (packetLastBand C).val; exact Nat.succ_le_of_lt hj)).jet
              [] z‖ ≤
          K * Real.exp (-c * (S.family.test q).path.joinCost j z.re) := by
  obtain ⟨off, anchor⟩ := P.anchor_offset
  obtain ⟨H₀, gate, holds⟩ :=
    Hilbert16.PackageProofs.FirstLeafTargetFamilies.leaf_terminal_old_join_decay
      (D := D) P.source S P.coupling.coupled P.coupling.control shift hrel hexpr
      P.clock off anchor raw piece
  exact ⟨H₀, gate, P.coupling.coupled.commonBound, P.coupling.coupled.sourcePrecision,
    P.coupling.coupled.commonBound_positive, P.coupling.coupled.sourcePrecision_positive,
    fun _ higher q sign j hj z hz ready => holds q sign j hj z hz (higher q z.re ready)⟩

end Hilbert16.Separation
