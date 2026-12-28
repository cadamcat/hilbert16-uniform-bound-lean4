import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledLogarithmicJets
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.HitModerate
import Hilbert16.CleanRoom.LogJetBound
import Hilbert16.CleanRoom.RelativeExpJet
import Hilbert16.CleanRoom.RelativeMonomialJet
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReplayStore
import Hilbert16.CleanRoom.Root
/-! # Relative variation and independent derivatives of the actual divisor -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedEndpoint.NearSamples

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D : ScheduledPreparedEndpoint source} {s : ℕ → ℕ} {z : ℕ → Space (D.n + D.k)}
  {γ : Space D.m} {w : ℕ → ℝ} {p : ℕ} {c : ℝ}
  (near : D.NearSamples s z) (strict : StrictMono s) (uncut : D.NoCut)
  (lim : Tendsto w atTop (𝓝 0)) (pos : ∀ᶠ a in atTop, 0 < w a)
  (power : 1 ≤ p) (hc : 0 < c)
  (moderate : Factors.moderate γ (D.field.scale ∘ z) w)

include near strict uncut lim pos power hc moderate

/-- Each independent derivative divided by the current monomial
has at most logarithmic power growth throughout the ball.
Source: `05-elimination.tex:120–131,156–173,264–304`. -/
theorem relative_jet (word : List (Fin (D.n + D.k))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ N : ℕ, ∀ᶠ a in atTop, ∀ x ∈ D.powerBall z w p c a,
      |ambientJet word (monomialValue D.field γ) x / monomialValue D.field γ x| ≤
        K * (1 + |Real.log (w a)|) ^ N := by
  have bound : LogJetBound (D.powerBall z w p c) w word.length (Real.log ∘ monomialValue D.field γ) := by
    obtain ⟨K, hK, N, jets⟩ :=
      near.logarithmic_jets strict uncut lim pos power hc (Nat.succ_pos word.length) moderate
    exact ⟨K, hK, N, jets.mono fun a h x hx j lo hi => h x hx j lo (Nat.le_succ_of_le hi)⟩
  obtain ⟨K, hK, N, estimate⟩ := LogJetBound.relative_jet word bound D.field.core.realDomain_open
    (log_monomial_analytic D.field γ) (near.powerBall_inside strict uncut lim power c)
  have read : Real.exp ∘ (Real.log ∘ monomialValue D.field γ) = monomialValue D.field γ := by
    funext y
    simp only [Function.comp_apply, monomialValue, Real.log_exp]
  rw [read] at estimate
  refine ⟨K, hK, N, ?_⟩
  filter_upwards [estimate] with a ha x hx
  simpa only [Function.comp_apply, monomialValue, Real.log_exp] using ha x hx

theorem log_variation {ε : ℝ} (positive : 0 < ε) :
    ∀ᶠ a in atTop, ∀ x ∈ D.powerBall z w p c a,
      |Real.log (monomialValue D.field γ x) - Real.log (monomialValue D.field γ (z a))| ≤ ε := by
  have bound := near.logarithmic_jets strict uncut lim pos power hc le_rfl moderate
  refine bound.variation pos lim power le_rfl (D.powerBall_convex z pos p hc) ?_ positive
  filter_upwards [near.powerBall_inside strict uncut lim power c] with a inside x hx
  exact (log_monomial_analytic D.field γ x (inside hx)).differentiableAt

/-- The ratio tends to one even when the transverse segment changes
inserted records. The same selection carries both power bounds.
Source: `05-elimination.tex:283–306,383–400,508–526`. -/
theorem ratio_and_moderate {t : ℕ → ℕ} (ht : Tendsto t atTop atTop)
    {x : ℕ → Space (D.n + D.k)} (close : ∀ᶠ a in atTop, x a ∈ D.powerBall z w p c (t a)) :
    Tendsto (fun a => monomialValue D.field γ (z (t a)) / monomialValue D.field γ (x a)) atTop (𝓝 1) ∧
    Factors.moderate γ (D.field.scale ∘ x) (w ∘ t) := by
  let f := monomialValue D.field γ
  have zero : Tendsto (fun a => Real.log (f (z (t a))) - Real.log (f (x a))) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [ht.eventually (near.log_variation strict uncut lim pos power hc moderate (half_pos hε)),
      close] with a ha hx
    rw [Real.dist_eq, sub_zero, abs_sub_comm]
    exact (ha _ hx).trans_lt (half_lt_self hε)
  have tend := zero.rexp
  rw [Real.exp_zero] at tend
  have ratio : Tendsto (fun a => f (z (t a)) / f (x a)) atTop (𝓝 1) := by
    refine tend.congr fun a => ?_
    simp only [f, monomialValue, Real.log_exp, Real.exp_sub]
  exact ⟨ratio, moderate.of_ratio lim pos ht ratio⟩

#print axioms relative_jet
#print axioms log_variation
#print axioms ratio_and_moderate

end Hilbert16.CleanRoom.ScheduledPreparedEndpoint.NearSamples
