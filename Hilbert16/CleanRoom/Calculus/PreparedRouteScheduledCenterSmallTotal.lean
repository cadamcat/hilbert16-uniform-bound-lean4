import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterNormalized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterSmallerWidth
/-! # A bounded quotient at the promoted width -/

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
  {order target : ℕ} (L : U.Lift order target)

private theorem shrink {A : Type} {F : Filter A} {j : ℕ} {a : ℝ} {f s w : A → ℝ}
    (unit : Tendsto (fun x => f x / s x ^ j) F (𝓝 a)) (pos : ∀ x, 0 < s x)
    (hj : 0 < j) (ratio : Tendsto (fun x => s x / w x) F (𝓝 0)) :
    Tendsto (fun x => f x / w x ^ j) F (𝓝 0) := by
  have limit := unit.mul (ratio.pow j)
  rw [zero_pow hj.ne', mul_zero] at limit
  refine limit.congr fun x => ?_
  rw [div_pow, div_mul_div_cancel₀ (pow_pos (pos x) j).ne']

set_option maxHeartbeats 800000 in
theorem small_total (formation : ScheduledPreparedFormationOn source) (depth : 1 ≤ target)
    (graph : E.GraphRecipe) (pos : ∀ a, 0 < ρ a) {ν : FlagExponent E.m} (strict : 0 < ν)
    (hl : 0 < l)
    (limit : Tendsto (fun a => Fit.baseWidth E ν l a / ρ a) atTop (𝓝 0))
    {v : ℝ} (unit : Tendsto (fun x => R.centerSum x / preparedCenterRoot E.field ν l x ^ (2*l))
      E.sourceFilter (𝓝 v)) :
    Tendsto (fun x => R.centerSum (L.pair.input x) /
      monomialValue L.result.field L.pair.width x ^ (2*l)) L.result.sourceFilter (𝓝 0) :=
  shrink (f := R.centerSum ∘ L.pair.input)
    (s := preparedCenterRoot E.field ν l ∘ L.pair.input)
    (w := monomialValue L.result.field L.pair.width) (j := 2*l)
    (unit.comp (L.pair.maps.tendsto_source L.pair.strict))
    (fun _ => Real.rpow_pos_of_pos (Real.exp_pos _) _) (by omega)
    (U.smaller_width L formation depth graph pos strict hl limit)

set_option maxHeartbeats 800000 in
/-- The lower sum is now negligible at the new power. The real
Taylor bound and the positive formation rule apply on a single
ordinary product before passing to the corrected sample.
Source: `05-elimination.tex:737–767,818–834`. -/
theorem form_of_small (Z : L.result.Correction) (formation : ScheduledPreparedFormationOn source)
    (uncut : H.endpoint.NoCut) (high : 1 < p) (large : p < target)
    (multiple : ∀ j, 1 ≤ j → j ≤ p → j ∣ l) (hl : 0 < l)
    {g : Space (n+1) → ℝ} (an : AnalyticAt ℝ g (Fin.append b u))
    (coeff : ∀ side, ((Y i).core.tree.array side).coeff 0 = realCoefficientGerm g an)
    (top : iteratedFDeriv ℝ p g (Fin.append b u) (fun _ => Pi.single (Fin.last n) 1) ≠ 0)
    (limit : Tendsto (fun x => R.centerSum (L.pair.input x) /
      monomialValue L.result.field L.pair.width x ^ (2*l)) L.result.sourceFilter (𝓝 0)) :
    Formed (R := R) L Z := by
  refine form_of_bound (R := R) L Z formation uncut U.aligned U.prepared.form high large
    an coeff top (K := 1) le_rfl ?_
  filter_upwards [limit.eventually (ge_mem_nhds one_pos)] with x h
  have pos : 0 < monomialValue L.result.field L.pair.width x := Real.exp_pos _
  exact total_controls multiple hl _ pos le_rfl ((div_le_iff₀ (pow_pos pos _)).mp h)

end Independent

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
