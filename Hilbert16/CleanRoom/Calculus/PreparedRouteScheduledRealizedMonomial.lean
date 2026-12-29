import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredDemand
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRealizedInputs
/-! # A strict monomial on the returned chart -/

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

namespace Terminal.Records

variable {T₀ : Terminal V} {D : T₀.Supply} {I : T₀.Occurrence D}
    {R} (J : Records I R)

theorem choose_exponent (I : T₀.Occurrence D) :
    ∃ μ : FlagExponent I.position.before.m, 0 < μ ∧
      HEq (exponentCoordinates I.position.before.m μ) (exponentCoordinates D.chart.m D.exponent) := by
  obtain ⟨_, _, _, _, start, _⟩ := D.chart.chain.suffix_map _ I.member
  have count := I.position.before.chain.initial_signature
  rw [start] at count
  have size := count.1.symm.trans D.chart.chain.initial_signature.1
  suffices same : ∀ {a b : ℕ}, a = b → ∀ ν : FlagExponent b, 0 < ν →
      ∃ μ : FlagExponent a, 0 < μ ∧ HEq (exponentCoordinates a μ) (exponentCoordinates b ν) from
    same size D.exponent D.order
  rintro a b rfl ν pos
  exact ⟨ν, pos, HEq.rfl⟩

variable {μ : FlagExponent I.position.before.m}

theorem initial_limit (pos : 0 < μ)
    (same : HEq (exponentCoordinates I.position.before.m μ) (exponentCoordinates D.chart.m D.exponent)) :
    Tendsto (fun a => I.position.before.field.monomial μ (J.initial a) / J.ρ a) atTop (𝓝 1) := by
  obtain ⟨ν, _, read, eq⟩ := scheduled_later_width (E := D.chart) I.position I.member pos
  have h : ν = D.exponent := by
    have coeff := eq_of_heq (eq.symm.trans same)
    rw [← exponentOfCoordinates_coordinates _ ν, coeff, exponentOfCoordinates_coordinates]
  subst ν
  refine (D.ratio.comp J.strict.tendsto_atTop).congr fun a => ?_
  exact congrArg (· / J.ρ a) (read _ (D.chart.anchors.admissible (J.index a)))

theorem realized_limit (formation : ScheduledPreparedFormationOn source) (pos : 0 < μ)
    (same : HEq (exponentCoordinates I.position.before.m μ) (exponentCoordinates D.chart.m D.exponent))
    {a : ℕ} (depth : 1 ≤ a) (accuracy : J.Accurate a) :
    Tendsto (fun b => I.position.before.field.monomial μ (J.realized b) / J.ρ b) atTop (𝓝 1) := by
  have low := J.initial_limit pos same
  obtain ⟨K, hK, close⟩ := J.close depth accuracy
  have gap : ∀ᶠ b in atTop, dist (J.realized b) (J.initial b) ≤
      (K*2)*I.position.before.field.monomial μ (J.initial b) := by
    filter_upwards [close, low.eventually (le_mem_nhds (half_lt_self one_pos))] with b h le
    rw [mul_assoc]
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hK.le)
    calc
      J.ρ b = 2 * (1/2 * J.ρ b) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((le_div_iff₀ (J.positive b)).mp le) zero_le_two
  have ok := D.chart.chain.earlier_uncut (uncut_chart D) I.position I.member
  have ratio := J.initial_near.width_ratio (I.position.strict.comp J.grows) ok formation pos
    (mul_pos hK zero_lt_two) gap J.frozen
  have both := ratio.2.mul low
  rw [one_mul] at both
  exact both.congr fun b => div_mul_div_cancel₀ (Real.exp_pos _).ne'

end Terminal.Records

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
