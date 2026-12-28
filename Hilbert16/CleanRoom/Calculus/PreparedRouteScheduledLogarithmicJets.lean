import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBackgroundBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledModerateScales
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.LogJetBound
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScaleLogJets
import Hilbert16.CleanRoom.StartComparison
/-! # Logarithmic derivatives on an independent power ball at the hit -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedEndpoint

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology ContDiff

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D : ScheduledPreparedEndpoint source} {s : ℕ → ℕ} {z : ℕ → Space (D.n + D.k)}
  {γ : Space D.m} {w : ℕ → ℝ} {order p : ℕ} {c : ℝ}

/-- The radius uses the chosen numerical width. Every original free
position stays fixed and the other inputs can vary. -/
def powerBall (D : ScheduledPreparedEndpoint source) (z : ℕ → Space (D.n + D.k))
    (w : ℕ → ℝ) (p : ℕ) (c : ℝ) :=
  region z w p (frozenSlice D.oldFree z) c

theorem powerBall_convex (D : ScheduledPreparedEndpoint source) (z : ℕ → Space (D.n + D.k))
    (pos : ∀ᶠ a in atTop, 0 < w a) (p : ℕ) (hc : 0 < c) :
    ∀ᶠ a in atTop, Convex ℝ (D.powerBall z w p c a) ∧ z a ∈ D.powerBall z w p c a ∧
      D.powerBall z w p c a ⊆ ball (z a) (c * w a ^ p) := by
  filter_upwards [pos] with a ha
  exact ⟨(convex_ball _ _).inter (frozenSlice_convex _ _ _),
    ⟨mem_ball_self (mul_pos hc (pow_pos ha _)), frozenSlice_anchor _ _ _⟩, inter_subset_left⟩

namespace NearSamples

variable (near : D.NearSamples s z) (strict : StrictMono s) (uncut : D.NoCut)
  (lim : Tendsto w atTop (𝓝 0)) (pos : ∀ᶠ a in atTop, 0 < w a)
  (power : 1 ≤ p) (hc : 0 < c) (one : 1 ≤ order)
  (moderate : Factors.moderate γ (D.field.scale ∘ z) w)

include near strict uncut lim power in
theorem powerBall_inside (c : ℝ) :
    ∀ᶠ a in atTop, D.powerBall z w p c a ⊆ D.field.core.realDomain := by
  have small : Tendsto (fun a => c * w a ^ p) atTop (𝓝 0) := by
    simpa only [zero_pow (by omega : p ≠ 0), mul_zero] using (lim.pow p).const_mul c
  exact (near.on_balls strict small uncut.source_inside).mono fun _ h _ hx => h _ hx

include near strict uncut lim pos power hc one moderate

/-- All scales at the nonzero positions have logarithmic derivative
bounds on the same ball, by triangular differentiation at the
actual background. Source: `05-elimination.tex:120–131,156–173,283–304`. -/
theorem scale_jets (i : Fin D.m) (active : γ i ≠ 0) :
    LogJetBound (D.powerBall z w p c) w order (fun x => D.field.core.realScaleFunction x i) := by
  classical
  let support := Finset.univ.filter (fun j => γ j ≠ 0)
  have hi : i ∈ support := Finset.mem_filter.mpr ⟨Finset.mem_univ _, active⟩
  have ne : support.Nonempty := ⟨i, hi⟩
  let j := support.min' ne
  have nz : γ j ≠ 0 := (Finset.mem_filter.mp (support.min'_mem ne)).2
  have first : ∀ a, a < j → γ a = 0 := by
    intro a ha
    by_contra nonzero
    exact ha.not_ge (support.min'_le a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, nonzero⟩))
  obtain ⟨K, hK, bound⟩ := near.moderate_scales strict uncut pos moderate j nz first
  have small : Tendsto (fun a => c * w a ^ p) atTop (𝓝 0) := by
    simpa only [zero_pow (by omega : p ≠ 0), mul_zero] using (lim.pow p).const_mul c
  exact LogJetBound.scales D.field.core j (near.powerBall_inside strict uncut lim power c)
    pos lim power one (D.powerBall_convex z pos p hc) hK bound
    (fun l _ => near.background_jets strict uncut small w order l) i (support.min'_le i hi)

/-- The logarithm of either sign of a two-sided moderate generator
has a fixed power bound in one plus the absolute log width. The
derivatives are ambient, even in directions fixed on the slice.
Source: `05-elimination.tex:120–131,156–173,283–304,508–526`. -/
theorem logarithmic_jets :
    LogJetBound (D.powerBall z w p c) w order (Real.log ∘ monomialValue D.field γ) := by
  let u := fun j y => D.field.core.realScaleFunction y j
  let g := fun x => ∑ j, (-γ j) * u j x
  have dom := near.powerBall_inside strict uncut lim power c
  have eq : ∀ᶠ a in atTop, ∀ x ∈ D.powerBall z w p c a,
      Real.log ∘ monomialValue D.field γ =ᶠ[𝓝 x] g := by
    filter_upwards [dom] with a inside x hx
    filter_upwards [D.field.core.realDomain_open.mem_nhds (inside hx)] with y hy
    simp only [Function.comp_apply, monomialValue, Real.log_exp, g, u,
      RealPacketField.scale_eq_real _ _ hy, neg_mul, Finset.sum_neg_distrib]
  refine LogJetBound.congr (f := g) ?_ eq
  refine LogJetBound.linear (fun j => -γ j) u ?_ ?_
  · filter_upwards [dom] with a inside x hx j
    exact ((LogJetBound.scale_smooth _ _).contDiffAt
      (D.field.core.realDomain_open.mem_nhds (inside hx))).of_le (by simp)
  · exact fun j nz => near.scale_jets strict uncut lim pos power hc one moderate j (neg_ne_zero.mp nz)

#print axioms powerBall_inside
#print axioms scale_jets
#print axioms logarithmic_jets

end NearSamples
end Hilbert16.CleanRoom.ScheduledPreparedEndpoint
