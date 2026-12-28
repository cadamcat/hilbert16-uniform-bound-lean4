import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FlagLogBound
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.EliminationNumerics.MonomialAnchors
/-! # The scale block of a moderate monomial at the current inputs -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedEndpoint

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationNumerics
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D : ScheduledPreparedEndpoint source} {s : ℕ → ℕ} {z : ℕ → Space (D.n + D.k)}
  {γ : Space D.m} {w : ℕ → ℝ}

/-- The first nonzero coefficient dominates on one neighborhood,
independently of the sign of that coefficient. The inputs may vary
in all the new free directions. Source: `05-elimination.tex:120–131,156–173`. -/
theorem NoCut.dominant_row (uncut : D.NoCut) (j : Fin D.m) (nz : γ j ≠ 0)
    (first : ∀ i, i < j → γ i = 0) :
    ∀ᶠ x in D.sourceFilter, ∀ i, j ≤ i →
      D.field.core.realScaleFunction x i * (|γ j| / 2) ≤ |∑ l, γ l * D.field.scale x l| := by
  apply uncut.source_test
  intro B
  have dominant := flag_dominant B.flag γ j first (half_pos (abs_pos.mpr nz))
  have later : ∀ᶠ a in atTop, ∀ i, j ≤ i → B.flag.scale a i ≤ B.flag.scale a j := by
    refine eventually_all.mpr fun i => ?_
    by_cases h : j < i
    · filter_upwards [(B.flag.hierarchy j i h).eventually (ge_mem_nhds one_pos)] with a le _
      simpa only [one_mul] using (div_le_iff₀ (B.flag.positive a j)).mp le
    · exact Eventually.of_forall fun a le => by rw [le_antisymm le (le_of_not_gt h)]
  filter_upwards [dominant, later] with a bound small i le
  have actual : D.field.core.realScaleFunction (B.point a) = B.flag.scale a := by
    funext l
    rw [D.field.core.realScale_identity _ (B.admissible a), ← B.flag_scale]
  rw [RealPacketField.scale_eq_real _ _ (B.admissible a), actual]
  refine (mul_le_mul_of_nonneg_right (small i le) (half_pos (abs_pos.mpr nz)).le).trans ?_
  have diff := abs_sub_abs_le_abs_sub (γ j * B.flag.scale a j) (∑ l, γ l * B.flag.scale a l)
  rw [abs_sub_comm, abs_mul, abs_of_pos (B.flag.positive a j)] at diff
  linarith

/-- Two-sided moderation bounds every scale that can occur when
differentiating this monomial. It suffices to know moderation at the
actual inputs reached by a suffix. Source: `05-elimination.tex:156–173,283–304`. -/
theorem NearSamples.moderate_scales (near : D.NearSamples s z) (strict : StrictMono s)
    (uncut : D.NoCut) (pos : ∀ᶠ a in atTop, 0 < w a)
    (moderate : Factors.moderate γ (D.field.scale ∘ z) w)
    (j : Fin D.m) (nz : γ j ≠ 0) (first : ∀ i, i < j → γ i = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ a in atTop, ∀ i, j ≤ i →
      D.field.core.realScaleFunction (z a) i ≤ B * (1 + |Real.log (w a)|) := by
  obtain ⟨N, bound⟩ := moderate.log_sum pos
  have hp := half_pos (abs_pos.mpr nz)
  refine ⟨(N : ℝ) / (|γ j| / 2), by positivity, ?_⟩
  filter_upwards [bound, (near.tendsto_source strict).eventually (uncut.dominant_row j nz first)]
    with a limit dominates i le
  rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  exact ((dominates i le).trans limit).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (Nat.cast_nonneg _))

#print axioms NoCut.dominant_row
#print axioms NearSamples.moderate_scales

end Hilbert16.CleanRoom.ScheduledPreparedEndpoint
