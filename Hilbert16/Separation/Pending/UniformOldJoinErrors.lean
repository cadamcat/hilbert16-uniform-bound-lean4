import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AdjacentLaterScales
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SuccessorOldJoinDecay
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.FamilyCoupling
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-!
# Join errors at the old joins of the family-level child coupling

At every old join `j < p`, the difference of adjacent pieces of every member's coupling at level
`p + 1` is the parent's join difference on the same path, transported to the successor state, times
the common normalization factor; it is `O(exp (−c V_j))` with one constant and one precision at every
point ready for any threshold above one gated threshold.
Source: 03-separation.tex:270–294,1065–1111,1336–1427.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private theorem exists_adjacent_later_scale_bound {R : PacketRequest m n k b}
    (A : ControlledPacketTests F b R ℕ)
    {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : DifferentiatedPacketBounds A E) (hm : 0 < m)
    {η : ℝ} (hη : 0 < η) :
    ∃ H : RateThreshold m, familyGate A H ∧
      ∀ j (hj : j.val + 1 < m) q sign (z : ℂ),
        z ∈ ((A.test q).geometry.room sign j).collar →
        H.Ready (A.test q).path z.re →
        (A.test q).geometry.error.value z.re ≤ η ∧
        ∀ l : Fin m, (⟨j.val + 1, hj⟩ : Fin m) ≤ l →
          0 ≤ (((A.test q).geometry.determination sign ⟨j.val + 1, hj⟩).scale l z).re ∧
          (((A.test q).geometry.determination sign ⟨j.val + 1, hj⟩).scale l z).re ≤
            2 * η * (A.test q).path.joinCost j z.re ∧
          ‖((A.test q).geometry.determination sign j).scale l z -
            ((A.test q).geometry.determination sign ⟨j.val + 1, hj⟩).scale l z‖ ≤
            B.constant * Real.exp (-B.joinPrecision / 2 *
              (A.test q).path.joinCost j z.re) :=
  Hilbert16.PackageProofs.FirstLeafTargetFamilies.leaf_adjacent_later_scale_bound A B hm hη

/-- Fix the actual pieces of the successor before the common comparison
threshold. Every later threshold retains the same join estimate.
Source: 03-separation.tex:91–147,270–294,1065–1136,1335–1394. -/
theorem exists_uniform_old_join_errors {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : UniformPrefixFamily D p ell) (a : ℝ) (hp : p.val + 1 < m)
    {R'' : PacketRequest m n k b} (S' : ControlledHistoryFamily D R'')
    {shift : ℝ}
    (hrel : P.source.Successor shift S') (hexpr : ExpressionsKept P.source.family S'.family)
    (raw : ∀ sign (j : Fin m), j ≤ (⟨p.val + 1, hp⟩ : Fin m) → (sign, ⟨j.castSucc, prefixCoefficients (Function.update ell p a) j⟩) ∈ R''.labels)
    (piece : ∀ q sign (j : Fin m), j ≤ (⟨p.val + 1, hp⟩ : Fin m) → FormulaEvaluation (S'.evaluation q)
      (coupledFormula sign j (⟨p.val + 1, hp⟩) (Function.update ell p a))
      (((S'.family.test q).geometry.room sign j).domain ∩
        (S'.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients (Function.update ell p a) j⟩)) :
    ∃ H₀ : RateThreshold m, familyGate S'.family H₀ ∧ ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∀ H : RateThreshold m, ThresholdAbove S'.family H H₀ →
      ∀ q sign (j : Fin m) (hj : j < p) (z : ℂ),
        z ∈ ((S'.family.test q).geometry.room sign j).collar →
        H.Ready (S'.family.test q).path z.re →
        ‖(piece q sign j (by change j.val ≤ p.val + 1; have := hj; change j.val < p.val at this; omega)).jet
              [] z -
            (piece q sign ⟨j.val + 1, by omega⟩
              (by change j.val + 1 ≤ p.val + 1; have := hj; change j.val < p.val at this; omega)).jet
              [] z‖ ≤
          K * Real.exp (-c * (S'.family.test q).path.joinCost j z.re) := by
  obtain ⟨off, anchor⟩ := P.anchor_offset
  have next (j : Fin m) (hj : j ≤ p) : j ≤ (⟨p.val + 1, hp⟩ : Fin m) :=
    Nat.le_succ_of_le hj
  obtain ⟨K, c, H₀, hK, hc, gate, holds⟩ :=
    Hilbert16.PackageProofs.FirstLeafTargetFamilies.leaf_successor_old_join_decay
      (D := D) (a := a) hp P.source S' P.coupling.coupled P.coupling.control
      shift hrel hexpr P.clock off anchor (fun sign j hj => raw sign j (next j hj))
      (fun q sign j hj => piece q sign j (next j hj))
  exact ⟨H₀, gate, K, c, hK, hc, fun _ higher q sign j hj z hz ready =>
    holds q sign j hj z hz (higher q z.re ready)⟩

end Hilbert16.Separation
