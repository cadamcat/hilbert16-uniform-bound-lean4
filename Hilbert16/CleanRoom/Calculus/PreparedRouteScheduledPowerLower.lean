import Hilbert16.LocalElimination.TestLaws
import Hilbert16.CleanRoom.Calculus.PreparedRouteOrdinarySegment
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPowerTransfer
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorAccuracy
/-! # Lower and upper bounds on the cut power balls -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedEndpoint.NearSamples

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D : ScheduledPreparedEndpoint source} {s : ℕ → ℕ} {z : ℕ → Space (D.n + D.k)}
  {β : Space D.m} {p : ℕ}

variable (near : D.NearSamples s z) (hs : StrictMono s) (uncut : D.NoCut)
  (strict : 0 < exponentOfCoordinates D.m β) (power : 1 ≤ p)
include near hs uncut strict power

/-- One spare width power absorbs the fixed comparison factors
on every specified ball of positive power.
Source: `05-elimination.tex:283–306,383–400`. -/
theorem lowerIn {f : Space (D.n + D.k) → ℝ} {C : ℝ} {N : ℕ}
    (bound : ∀ᶠ x in D.sourceFilter, monomialValue D.field β x ^ N ≤ C * |f x|) :
    LowerIn z (monomialValue D.field β ∘ z) p (frozenSlice D.oldFree z) (N + 1) (fun _ => f) := by
  let W := monomialValue D.field β
  have small : Tendsto (W ∘ z) atTop (𝓝 0) := (uncut.monomial_zero strict).comp (near.tendsto_source hs)
  have pay := small.const_mul (2 ^ N * C)
  rw [mul_zero] at pay
  have radius : Tendsto (fun a => 1 * W (z a) ^ p) atTop (𝓝 0) := by
    simpa only [one_mul, zero_pow (show p ≠ 0 by omega), Function.comp_def] using small.pow p
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [near.on_balls hs radius bound, near.width_comparison hs uncut strict power,
    pay.eventually (ge_mem_nhds one_pos)] with a lower compare cap x hx
  have pos : 0 < W (z a) := Real.exp_pos _
  change W (z a) ^ (N + 1) ≤ |f x|
  calc
    _ ≤ (2 * W x) ^ N * W (z a) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos.le (compare x hx).2 N) pos.le
    _ ≤ (2 ^ N * (C * |f x|)) * W (z a) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (lower x hx) (by positivity)) pos.le
    _ = (2 ^ N * C * W (z a)) * |f x| := by ring
    _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) cap

/-- A positive slot has no forward power loss at any given order.
Source: `04-calculus.tex:197–205,561–605`, `05-elimination.tex:264–281`. -/
theorem slot_growth (i : Fin (D.d + 1)) (order : ℕ) :
    GrowIn z (monomialValue D.field β ∘ z) p (frozenSlice D.oldFree z) order 0
      (fun _ => (D.slots i).value) := by
  obtain ⟨C, hC, bound⟩ := Route.selected_positive_uniform_segment (B := D.anchors)
    (D.chain.rawReady.1.complex i) (D.chain.rawReady.2.2.1 i)
    (fun _ _ => rfl) (D.chain.solverReady.2.1 i) [] order
  have jets : ∀ᶠ x in D.sourceFilter, AnalyticAt ℝ (D.slots i).value x ∧
      ∀ j ≤ order, ‖iteratedFDeriv ℝ j (D.slots i).value x‖ ≤ C := by
    apply source_of_sequences
    intro u y hu close
    have here := bound y y u (close.tracks hu) ((close.tendsto_source hu).eventually uncut.source_inside)
      (Eventually.of_forall fun _ _ => rfl) (by simp)
    exact here.mono fun a h =>
      ⟨(h _ (left_mem_segment ℝ _ _)).2.1, (h _ (left_mem_segment ℝ _ _)).2.2.2⟩
  have small := (uncut.monomial_zero strict).comp (near.tendsto_source hs)
  have radius : Tendsto (fun a => 1 * (monomialValue D.field β ∘ z) a ^ p) atTop (𝓝 0) := by
    simpa only [one_mul, zero_pow (show p ≠ 0 by omega)] using small.pow p
  refine ⟨1, C, one_pos, hC, ?_⟩
  filter_upwards [near.on_balls hs radius jets] with a ha x hx
  exact ⟨(ha x hx).1.contDiffAt, fun j hj => by rw [pow_zero, mul_one]; exact (ha x hx).2 j hj⟩

end Hilbert16.CleanRoom.ScheduledPreparedEndpoint.NearSamples
