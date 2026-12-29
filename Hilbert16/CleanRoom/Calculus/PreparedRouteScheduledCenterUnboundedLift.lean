import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterBoundedLift
/-! # The promoted lift at a larger transverse scale -/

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


namespace Output

variable {R} (Y₀ : R.Output)

private theorem divided_visible {δ : NumericalWidth} {c : ℝ} (hc : 0 < c) :
    Visible δ (fun a => δ.value a / c) := by
  refine ⟨2, by omega, ?_⟩
  filter_upwards [δ.tends_zero.eventually (ge_mem_nhds (inv_pos.mpr hc))] with a h
  rw [abs_of_pos (div_pos (δ.positive a) hc), sq, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left h (δ.positive _).le

set_option maxHeartbeats 1000000 in
/-- Promote the actual transverse coordinate only after the
lower chart is fixed. The resulting limit is nonzero, including
when the promotion adds a free input.
Source: `05-elimination.tex:818–834`. -/
theorem unbounded (laws : ScheduledPreparedRouteLaws source) (all : ScheduledRebaseFamilies source)
    (uncut : H.endpoint.NoCut) (high : 1 < p)
    (multiple : ∀ j, 1 ≤ j → j ≤ p → j ∣ l) (hl : 0 < l)
    {g : Space (n+1) → ℝ} (an : AnalyticAt ℝ g (Fin.append b u))
    (coeff : ∀ side, ((Y i).core.tree.array side).coeff 0 = realCoefficientGerm g an)
    (top : iteratedFDeriv ℝ p g (Fin.append b u) (fun _ => Pi.single (Fin.last n) 1) ≠ 0)
    (total : E.n + E.k = n + k) (sees : Visible V.width (scheduledSamples V.lower V.slot)) (floor : V.TransverseFloor)
    (limit : Tendsto (fun a => Fit.baseWidth E Y₀.exponent l a / V.width.value (R.clock a)) atTop (𝓝 0)) :
    ∃ Z : R.Lift, Z.reduced.limit.value Z.actual.correction.result.b ≠ 0 := by
  obtain ⟨U⟩ := R.promotion_reference floor Y₀.family Y₀.graph Y₀.uncut
  obtain ⟨Q, prior, ⟨cal⟩⟩ := U.calibrate
  have current := all prior _ rfl Q.graph (Q.history.noCut U.uncut)
  obtain ⟨ξ, h⟩ := Q.replacement
  obtain ⟨J⟩ := cal.prepare (D := U.change.result) (R := Q) laws current U.uncut
    (w := R.paired.slot V.widthSlot) R.transverse (fun _ => rfl)
  obtain ⟨N, den, W, reach, bound⟩ := Y₀.condition_floor sees
  obtain ⟨K⟩ := U.realize cal prior h J laws uncut Y₀.graph Y₀.uncut high
    den W reach bound p (p+1) (by omega)
  have regular : J.ratio J.result.b ≠ 0 := by
    change lateralSign Q.sign * Real.exp _ ≠ 0
    exact mul_ne_zero (by cases Q.sign <;> simp [lateralSign]) (Real.exp_pos _).ne'
  have pos (a : ℕ) : 0 < U.scaled cal a := div_pos (V.width.positive _) (U.positive cal)
  have small : Tendsto (U.scaled cal) atTop (𝓝 0) := by
    have lim := (V.width.tends_zero.comp R.strict.tendsto_atTop).div_const (U.unitValue cal)
    rw [zero_div] at lim
    exact lim
  have slow : Tendsto (fun a => Fit.baseWidth E Y₀.exponent l a / U.scaled cal a) atTop (𝓝 0) := by
    have lim := limit.mul_const (U.unitValue cal)
    rw [zero_mul] at lim
    exact lim.congr fun a => by rw [PromotionReference.scaled, div_div_eq_mul_div, div_mul_eq_mul_div]
  obtain ⟨Z, good⟩ := K.dominant Y₀ laws.formation uncut high (by omega) multiple hl
    an coeff top pos regular slow
  exact ⟨⟨U.scaled cal, pos, small, divided_visible (δ := alongFloor V.width R.clock R.strict) (U.positive cal),
    U.independent cal Y₀.uncut prior h J, _, _, W, reach, K, Z,
    (K.degree Q.balance).2.trans (Nat.add_le_add_right Y₀.degree 1),
    (K.degree Q.balance).1.trans (congrArg (· + 1) total)⟩, good⟩

end Output

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
