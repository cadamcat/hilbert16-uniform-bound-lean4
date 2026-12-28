import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBackgroundBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentDivisor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledLogarithmicJets
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceModerate
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.ReciprocalNear
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Current monomial estimates on power balls of the sampled width -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedEndpoint

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D : ScheduledPreparedEndpoint source} {s : ℕ → ℕ} {z : ℕ → Space (D.n + D.k)}
  {β : Space D.m} {p order target : ℕ}

theorem NoCut.moderate_self (uncut : D.NoCut) (strict : 0 < exponentOfCoordinates D.m β) :
    D.SourceModerate β β := by
  refine ⟨1, ?_⟩
  filter_upwards [(uncut.monomial_zero strict).eventually (ge_mem_nhds one_pos)] with x hx
  have pos : 0 < monomialValue D.field β x := Real.exp_pos _
  rw [pow_one]
  exact ⟨le_rfl, hx.trans (one_le_inv₀ pos |>.mpr hx)⟩

namespace NearSamples

variable (near : D.NearSamples s z) (hs : StrictMono s) (uncut : D.NoCut)
  (strict : 0 < exponentOfCoordinates D.m β) (power : 1 ≤ p)
include near hs uncut strict power

/-- On each fixed positive power ball the monomial used in the
formula is comparable with its value at the selected input.
Source: `05-elimination.tex:120–131,295–306,383–400`. -/
theorem width_comparison :
    let W := monomialValue D.field β
    ∀ᶠ a in atTop, ∀ x ∈ D.powerBall z (W ∘ z) p 1 a,
      W x ≤ 2 * W (z a) ∧ W (z a) ≤ 2 * W x := by
  intro W
  have small := (uncut.monomial_zero strict).comp (near.tendsto_source hs)
  have variation := (uncut.moderate_self strict).log_close uncut strict one_pos
    (Real.log_pos (show (1 : ℝ) < 2 by norm_num))
  filter_upwards [(near.tendsto_source hs).eventually variation, small.eventually (ge_mem_nhds one_pos)]
    with a control unit x hx
  have pos : 0 < W (z a) := Real.exp_pos _
  have hxpos : 0 < W x := Real.exp_pos _
  have short : dist x (z a) ≤ 1 * W (z a) :=
    (mem_ball.mp hx.1).le.trans (mul_le_mul_of_nonneg_left (pow_le_of_le_one pos.le unit (by omega)) zero_le_one)
  have bounds : -Real.log 2 ≤ Real.log (W x) - Real.log (W (z a)) ∧
      Real.log (W x) - Real.log (W (z a)) ≤ Real.log 2 := abs_le.mp (control x short hx.2).2
  constructor
  · rw [← Real.log_le_log_iff hxpos (by positivity), Real.log_mul (by norm_num) pos.ne']
    exact sub_le_iff_le_add.mp bounds.2
  · rw [← Real.log_le_log_iff pos (by positivity), Real.log_mul (by norm_num) hxpos.ne']
    linarith only [bounds.1]

/-- Convert a differentiated error with the width evaluated at each
input to the comparison at the sampled width on a cut power ball. -/
theorem nearIn {f g : Space (D.n + D.k) → ℝ} {K : ℝ} (pos : 0 < K)
    (smooth : ∀ᶠ x in D.sourceFilter, ContDiffAt ℝ order f x ∧ ContDiffAt ℝ order g x)
    (bound : ∀ᶠ x in D.sourceFilter, ∀ j ≤ order,
      ‖iteratedFDeriv ℝ j (f - g) x‖ ≤ K * monomialValue D.field β x ^ target) :
    NearIn z (monomialValue D.field β ∘ z) p (frozenSlice D.oldFree z) order target
      (fun _ => f) (fun _ => g) := by
  let W := monomialValue D.field β
  have small := (uncut.monomial_zero strict).comp (near.tendsto_source hs)
  have radius : Tendsto (fun a => 1 * W (z a) ^ p) atTop (𝓝 0) := by
    simpa only [one_mul, zero_pow (show p ≠ 0 by omega), Function.comp_def, W] using small.pow p
  refine ⟨1, K * 2 ^ target, one_pos, by positivity, ?_⟩
  filter_upwards [near.on_balls hs radius (smooth.and bound), near.width_comparison hs uncut strict power]
    with a estimates scale x hx
  obtain ⟨⟨hf, hg⟩, jets⟩ := estimates x hx
  refine ⟨hf, hg, fun j hj => (jets j hj).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le (scale x hx).1 _) pos.le

#print axioms width_comparison
#print axioms nearIn

end NearSamples

#print axioms NoCut.moderate_self

end Hilbert16.CleanRoom.ScheduledPreparedEndpoint
