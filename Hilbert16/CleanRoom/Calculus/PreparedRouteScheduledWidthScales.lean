import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAffineWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.EliminationNumerics.MonomialAnchors
import Hilbert16.EliminationNumerics.Monomials
import Hilbert16.Retest.PrefixSupport
/-! # Logarithmic control of all scales from the first width index onward -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedEndpoint

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.LocalElimination Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D : ScheduledPreparedEndpoint source}

/-- On the common ordinary neighborhood each individual scale
escapes, including for varying added free inputs.
Source: `02-flags.tex:192–259`, `05-elimination.tex:120–175`. -/
theorem NoCut.scales_large (uncut : D.NoCut) :
    ∀ᶠ x in D.sourceFilter, ∀ i, 1 ≤ D.field.core.realScaleFunction x i := by
  apply uncut.source_test
  intro B
  apply eventually_all.mpr
  intro i
  filter_upwards [(tendsto_atTop.mp (B.flag.diverges i)) 1] with a ha
  rw [D.field.core.realScale_identity _ (B.admissible a), ← B.flag_scale]
  exact ha

/-- A uniform constant works on an ordinary neighborhood. The
logarithm on the right is evaluated at the same input as each scale.
Source: `05-elimination.tex:120–175,436–443`. -/
theorem NoCut.width_scale_bound (uncut : D.NoCut)
    (ν : FlagExponent D.m) (strict : 0 < ν) (c : ℝ) (u : Space D.n) :
    ∃ (first : Fin D.m) (C : ℝ), 0 < C ∧
      (∀ i, i < first → exponentCoordinates D.m ν i = 0) ∧
      ∀ᶠ x in D.sourceFilter, ∀ i, first ≤ i → D.field.core.realScaleFunction x i ≤
        C * (1 + |Real.log (D.affineWidth ν c u x)|) := by
  obtain ⟨first, zeros, pos⟩ := Series.first_difference strict
  simp only [Series.coordinates_zero] at zeros pos
  let γ := exponentCoordinates D.m ν
  let g (t : Space D.n) := c + ∑ j, u j * t j
  let M := |g D.b| + 1
  have hM : 0 ≤ M := by unfold M; positivity
  have positive : 0 < γ first := pos
  have before (i) (hi : i < first) : γ i = 0 := (zeros i hi).symm
  refine ⟨first, 2 * (1 + M) / γ first, by positivity, before, ?_⟩
  apply uncut.source_test
  intro B
  have cont : Continuous g := by unfold g; fun_prop
  have bounded : ∀ᶠ a in atTop, |g (packetOrdinaryInput (B.point a))| ≤ M :=
    ((cont.tendsto D.b).comp B.ordinary_converges).abs.eventually
      (ge_mem_nhds (lt_add_one _))
  have dominant := Hilbert16.EliminationNumerics.flag_dominant B.flag γ first before (half_pos positive)
  have smaller : ∀ᶠ a in atTop, ∀ i, first ≤ i → B.flag.scale a i ≤ B.flag.scale a first := by
    refine eventually_all.mpr fun i => ?_
    by_cases lt : first < i
    · filter_upwards [(B.flag.hierarchy first i lt).eventually (ge_mem_nhds one_pos)] with a ha _
      rw [div_le_iff₀ (B.flag.positive a first), one_mul] at ha
      exact ha
    · exact Eventually.of_forall fun a i_le => by rw [le_antisymm i_le (le_of_not_gt lt)]
  filter_upwards [bounded, dominant, smaller] with a bound dominates small i ordered
  have actual : D.field.core.realScaleFunction (B.point a) = B.flag.scale a := by
    funext j
    rw [D.field.core.realScale_identity _ (B.admissible a), ← B.flag_scale]
  rw [actual]
  refine (small i ordered).trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ positive, D.log_affineWidth,
    RealPacketField.scale_eq_real _ _ (B.admissible a), actual]
  let L := -(∑ j, γ j * B.flag.scale a j) - g (packetOrdinaryInput (B.point a))
  change B.flag.scale a first * γ first ≤ 2 * (1 + M) * (1 + |L|)
  have lower := (abs_le.mp dominates).1
  have error := (abs_le.mp bound).1
  have product := mul_nonneg hM (abs_nonneg L)
  have sign := neg_le_abs L
  dsimp only [L] at *
  nlinarith

#print axioms NoCut.scales_large
#print axioms NoCut.width_scale_bound

end Hilbert16.CleanRoom.ScheduledPreparedEndpoint
