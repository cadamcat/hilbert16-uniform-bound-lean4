import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledLogarithmicJets
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRelativeJets
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceModerate
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.UnitModeration
import Hilbert16.EliminationNumerics.Basic
import Hilbert16.Retest.PrefixSupport
/-! # Relative estimates with the width evaluated at the current point -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedEndpoint

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.EliminationNumerics
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D : ScheduledPreparedEndpoint source} {γ β : Space D.m}

theorem NoCut.monomial_zero (uncut : D.NoCut) (positive : 0 < exponentOfCoordinates D.m β) :
    Tendsto (monomialValue D.field β) D.sourceFilter (𝓝 0) := by
  refine tendsto_def.mpr fun U hU => uncut.source_test (test := fun x => monomialValue D.field β x ∈ U) ?_
  intro B
  have limit := strict_monomial_decay D.field B positive
  simp only [Function.comp_def, RealPacketField.monomial, exponentCoordinates_ofCoordinates] at limit
  exact limit.eventually hU

namespace SourceModerate

variable (moderate : D.SourceModerate γ β) (uncut : D.NoCut) (positive : 0 < exponentOfCoordinates D.m β)
include moderate uncut positive

/-- A single factor of the current strict width absorbs every
fixed logarithmic jet loss. Source: `05-elimination.tex:120–131,156–173,283–306`. -/
theorem relative_decay (word : List (Fin (D.n + D.k))) :
    Tendsto (fun x => monomialValue D.field β x *
      (ambientJet word (monomialValue D.field γ) x / monomialValue D.field γ x)) D.sourceFilter (𝓝 0) := by
  refine tendsto_def.mpr fun U hU => source_of_sequences (D := D) ?_
  intro s z hs near
  let w := monomialValue D.field β ∘ z
  have pos : ∀ᶠ a in atTop, 0 < w a := Eventually.of_forall fun _ => Real.exp_pos _
  have small : Tendsto w atTop (𝓝 0) := (uncut.monomial_zero positive).comp (near.tendsto_source hs)
  obtain ⟨K, hK, N, jets⟩ :=
    near.relative_jet hs uncut small pos le_rfl one_pos (moderate.at_samples near hs) word
  have right : Tendsto w atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨small, pos⟩
  have upper := ((tendsto_logLoss_mul_pow_nhdsGT N 1 le_rfl).comp right).const_mul K
  rw [mul_zero] at upper
  have limit : Tendsto (fun a => w a *
      (ambientJet word (monomialValue D.field γ) (z a) / monomialValue D.field γ (z a))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ upper
    filter_upwards [jets, D.powerBall_convex z pos 1 one_pos, pos] with a ha ball hp
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp, mul_comm, Function.comp_apply, pow_one, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ha _ ball.2.1) hp.le
  exact limit.eventually hU

/-- Compare logarithms on a segment of length bounded by a fixed
multiple of the width at its starting point. The starting point
ranges over a single independent neighborhood.
Source: `05-elimination.tex:295–304,436–443,508–526`. -/
theorem log_close {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ x in D.sourceFilter, ∀ y : Space (D.n + D.k),
      dist y x ≤ c * monomialValue D.field β x →
      (∀ j, y (Fin.natAdd D.n (D.oldFree j)) = x (Fin.natAdd D.n (D.oldFree j))) →
      y ∈ D.field.core.realDomain ∧
        |Real.log (monomialValue D.field γ y) - Real.log (monomialValue D.field γ x)| ≤ ε := by
  apply source_of_sequences
  intro s z hs near
  let w := monomialValue D.field β ∘ z
  have pos : ∀ᶠ a in atTop, 0 < w a := Eventually.of_forall fun _ => Real.exp_pos _
  have small : Tendsto w atTop (𝓝 0) := (uncut.monomial_zero positive).comp (near.tendsto_source hs)
  have change := near.log_variation hs uncut small pos le_rfl (show 0 < c + 1 by positivity)
    (moderate.at_samples near hs) hε
  filter_upwards [change, near.powerBall_inside hs uncut small le_rfl (c + 1), pos]
    with a logdiff room hp y close fixed
  have hy : y ∈ D.powerBall z w 1 (c + 1) a := by
    refine ⟨mem_ball.mpr ?_, fixed⟩
    rw [pow_one]
    exact close.trans_lt (mul_lt_mul_of_pos_right (lt_add_one c) hp)
  exact ⟨room hy, logdiff _ hy⟩

#print axioms relative_decay
#print axioms log_close

end SourceModerate

#print axioms NoCut.monomial_zero

end Hilbert16.CleanRoom.ScheduledPreparedEndpoint
