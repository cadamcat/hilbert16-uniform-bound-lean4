import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRealized
/-! # Corrected realization of a previously inserted promotion -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {b : Space n} {u : Space 1}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {H : ScheduledPreparedChain source free Y B}
  {i : Fin (d + 1)} {p l : ℕ} {C : ScheduledEvenCenter H i p l}
  {E : ScheduledPreparedEndpoint source} {V : C.VisibleCall} (R : V.Past E)

open Hilbert16.FlagSequences ScheduledComparedLift


namespace Independent

variable {R} {ρ : ℕ → ℝ} (U : R.Independent ρ)
  {q : ℕ} (W : Lower E R.position q) (Y₁ : W.External) {N t order target : ℕ}

/-- The reference discrepancy may be measured in the numerical
width. It is converted to the strict monomial only at the trial.
Source: `05-elimination.tex:836–861`. -/
theorem error_at_reference (L : U.Lift order target)
    {K : ℝ} (pos : 0 ≤ K)
    (bound : ∀ᶠ j in atTop, dist (R.target j) (U.reference j) ≤ K * ρ j ^ target) :
    ∀ᶠ a in atTop, dist (R.target (L.pair.clock a)) (U.argument.input (L.reference a)) ≤
      K * 2^target * L.referenceWidth a ^ target := by
  obtain ⟨_, sample, limit⟩ := U.readings L
  filter_upwards [L.pair.strict.tendsto_atTop.eventually (U.discrepancy.and bound),
    limit.eventually (le_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with a h lower
  have le : ρ (L.pair.clock a) ≤ 2 * L.referenceWidth a := by
    linarith only [(le_div_iff₀ h.1.1).mp lower]
  rw [sample, mul_assoc, ← mul_pow]
  exact h.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.1.1.le le target) pos)

set_option maxHeartbeats 800000 in
theorem realize_external (laws : ScheduledPreparedRouteLaws source) (uncut : H.endpoint.NoCut)
    (graph : E.GraphRecipe) (ok : E.NoCut) (moderate : U.Moderate)
    (reach : Covers (R := R) W) (conditioned : W.Conditioned ρ N)
    (order t : ℕ) (pos : 1 ≤ order)
    (inserted : U.parameter ∈ range U.paired.position)
    (axis : U.prepared.direction U.parameter (Fin.castAdd U.prepared.result.k U.argument.axis) = 0)
    (physical : ∀ i, U.prepared.direction U.parameter (row U.argument (W.rows i)) = 0)
    (record : Y₁.Accurate (fun i => U.prepared.direction U.parameter (row U.argument i)) ρ (4*N+4+t))
    {K : ℝ} (nonneg : 0 ≤ K)
    (bound : ∀ᶠ j in atTop, dist (R.target j) (U.reference j) ≤ K * ρ j ^ ((4*N+4+t)+4*N)) :
    Nonempty (U.Realized W N order t) := by
  obtain ⟨L⟩ := U.lift laws graph ok moderate order ((4*N+4+t)+4*N)
  obtain ⟨idx, sample, limit⟩ := U.readings L
  obtain ⟨c, hc, direct⟩ := U.direct
  have physicalSamples := fun a => (congrArg R.paired.project (sample a)).trans (U.projected _)
  have pay := U.error_at_reference L nonneg bound
  obtain ⟨h, G, fixed, rows, eq, projected, M, Z, positive, recipe, good, through, clock, points⟩ :=
    external_hit (R := R) L W Y₁ uncut reach idx physicalSamples pos U.prepared.form laws.formation
      U.prepared.positive U.prepared.calibrated _ (U.prepared.unit_direction U.parameter)
      axis physical hc direct (N := N) (t := t) rfl conditioned record limit
      (mul_nonneg nonneg (pow_nonneg (by norm_num) _)) pay
  exact ⟨⟨L, h, G, fixed, rows, eq, fun v => (projected (v, 0)).trans (Y₁.restrict v),
    fun fresh => (fresh inserted).elim, M, Z, positive, recipe, good, through, clock, points⟩⟩

end Independent

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
