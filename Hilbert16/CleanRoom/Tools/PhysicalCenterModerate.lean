import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.BoundedPhysicalCosts
import Hilbert16.CleanRoom.Tools.UnboundedVisible
import Hilbert16.CleanRoom.Tools.WidthPowerTransfer
import Hilbert16.CleanRoom.UnitModeration
import Hilbert16.Retest.PrefixSupport
/-! # Lower terminal bounds measured by the actual center root -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace InductionCases

/-- The positive monomial root of a strict leading exponent tends
to zero on the actual completed center. -/
theorem centerScale_decay (E : Endpoint source) (i : Fin (E.d+1))
    (nz : ¬ (E.slots i).core.tree.array.IsZero) (positive : 0 < E.firstExponent i nz)
    {l : ℕ} (hl : 0 < l) :
    Tendsto (centerScale E i nz l) atTop (𝓝 0) := by
  have decay := strict_monomial_decay E.field E.anchors positive
  have powLim : Tendsto (fun a => centerScale E i nz l a ^ (2*l)) atTop (𝓝 0) :=
    decay.congr fun a => (centerScale_pow E i nz hl a).symm
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [powLim.eventually (gt_mem_nhds (pow_pos he (2*l)))] with a ha
  rw [Real.dist_eq,sub_zero,abs_of_pos (centerScale_pos E i nz l a)]
  exact (pow_lt_pow_iff_left₀ (centerScale_pos E i nz l a).le he.le (by omega : 2*l ≠ 0)).mp ha

/-- A fixed power of the actual positive center root is below
the original lower scalar size. This pays the change of
controlling width in all terminal power estimates. -/
theorem centerScale_controls_unit (E : Endpoint source) (i : Fin (E.d+1))
    (nz : ¬ (E.slots i).core.tree.array.IsZero) (positive : 0 < E.firstExponent i nz)
    {l : ℕ} (hl : 0 < l) (unit : E.UnitAt i) :
    ∀ᶠ a in atTop, 0 < centerScale E i nz l a ∧ centerScale E i nz l a ≤ 1 ∧
      0 < min 1 |E.samples i a| ∧ centerScale E i nz l a ^ (2*l+1) ≤ min 1 |E.samples i a| := by
  obtain ⟨c,hc,lower⟩ := unit_center_lower E i l hl unit nz
  have decay := centerScale_decay E i nz positive hl
  filter_upwards [lower,decay.eventually (gt_mem_nhds (lt_min hc one_pos))] with a ha hb
  have pos := centerScale_pos E i nz l a
  have small : centerScale E i nz l a ≤ 1 := (hb.trans_le (min_le_right _ _)).le
  have bound : centerScale E i nz l a ^ (2*l+1) ≤ |E.samples i a| := by
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_right (hb.trans_le (min_le_left _ _)).le (pow_nonneg pos.le _)).trans ha
  exact ⟨pos,small,lt_min one_pos ((mul_pos hc (pow_pos pos _)).trans_le ha),
    le_min (pow_le_one₀ pos.le small) bound⟩

end InductionCases

namespace LiftRequest

variable {X I Y J D : Endpoint source} {C : Segment Y J D} {L : Layout C e r}

/-- The terminal square map is moderate at the actual transverse
width once a fixed power of this width is below the previous
controlling width. The paid monomial factors pass through the
same power comparison at the transported center hit. -/
theorem moderate_of_terminal_power (R : LiftRequest X I L) (regular : L.Regular)
    {ρ : ℕ → ℝ} {N order : ℕ} {powers : Powers}
    (bounds : L.Bounds ρ (max order 2 + 1) powers none)
    (charges : ∀ γ ∈ Factors.inventory J.F J.instructions C.changes,
      Factors.moderate γ (fun t => J.field.scale (R.hit t)) ρ)
    (floor : ∀ᶠ a in atTop, 0 < R.referenceTransverse a ∧ R.referenceTransverse a ≤ 1 ∧
      0 < ρ a ∧ R.referenceTransverse a ^ N ≤ ρ a) :
    R.Moderate (powers.weakenWidth N) order := by
  refine ⟨regular,bounds.weakenWidth floor,?_⟩
  intro γ member
  obtain ⟨M,near⟩ := charges γ member
  refine ⟨N*M,?_⟩
  filter_upwards [near,floor] with a ha hf
  have cmp : R.referenceTransverse a ^ (N*M) ≤ ρ a ^ M := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_pos hf.1 N).le hf.2.2.2 M
  exact ⟨cmp.trans ha.1,cmp.trans ha.2⟩

end LiftRequest

#print axioms InductionCases.centerScale_decay
#print axioms InductionCases.centerScale_controls_unit
#print axioms LiftRequest.moderate_of_terminal_power

end Hilbert16.CleanRoom
