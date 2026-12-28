import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRetainedDerivativeEstimates
import Hilbert16.CleanRoom.Calculus.AngularSourceReserve
import Hilbert16.OwningSymbols.SymbolSourceOrigins
import Hilbert16.OwningSymbols.Tails
/-! # A measured lower bound on the rates of retained sources

A multiplier keeps the underlying cost and consumes only a fraction of
its exponent. The comparison uses the product of the precision and the
cost lower bound, so it is independent of the normalization of the cost.
Source: 03-separation.tex:174–205; 04-calculus.tex:407–429,513–527.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

/-- The selected source list has a uniform rate in units of each term's
own geometric cost. -/
def HasMeasuredSourceFloor (B : UniformPacketBounds A E) (rate : ℝ) : Prop :=
  ∀ s : PacketSourceIndex B, rate ≤ s.term.precision * s.term.costLower

/-- A common precision and cost lower bound already supplies a physical
rate, before any cost normalization. -/
theorem HasMeasuredSourceFloor.of_precision (B : UniformPacketBounds A E) {σ : ℝ}
    (positive : 0 ≤ σ) (paid : σ ≤ B.sourcePrecision) :
    HasMeasuredSourceFloor B (σ ^ 2) := by
  intro s
  rw [pow_two]
  exact mul_le_mul (paid.trans (B.source_precision _ _ _ _ _ _ _ _ _))
    (paid.trans (B.source_cost_lower _ _ _ _ _ _ _ _ _)) positive s.term.precision_positive.le

/-- On the exact supported symbol term, the whole physical precision is
the reserved share of its original term, including at a cutoff. -/
theorem retainedOrigin_product {B : DifferentiatedPacketBounds A E} {i : ι} {sign : Bool}
    {j : Fin m} {H : RateThreshold m} {r : ℝ} {e : PacketEvaluation C (A.test i)}
    {s : PacketSource e sign j H} (origin : PacketSourceRetainedOrigin B i sign j H r s) :
    ∃ a : PacketSourceIndex B.toUniformPacketBounds,
      a.member = i ∧ a.sign = sign ∧ a.band = j ∧
      HEq s.mechanism a.term.mechanism ∧ s.cost = a.term.cost ∧
      s.precision * s.costLower = r * (a.term.precision * a.term.costLower) := by
  obtain ⟨a, member, fromSign, band, mechanism, cost, precision, lower, _⟩ := origin
  exact ⟨a, member, fromSign, band, mechanism, cost, by rw [precision, lower, mul_assoc]⟩

/-- For the literal retained sources of an owning tail, a raised input
reserve determines the fraction of the original physical rate. -/
theorem retainedTailOrigins_measuredFloor {S : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {L : ∀ i, TailEvalOn S V (E i)} {B : DifferentiatedPacketBounds A E}
    {TB : TailLabelBoundsOn S V A E B L} {rate r : ℝ}
    (origin : TailLabelBoundsRetainedOrigins B TB) (paid : HasMeasuredSourceFloor B.toUniformPacketBounds rate)
    (rate0 : 0 ≤ rate) (r0 : 0 ≤ r) (below : r ≤ B.joinReserve) :
    r * B.sourcePrecision ≤ TB.sourcePrecision ∧
    ∀ i sign j α ha word hw direction q,
      let src := (TB.sources i sign j α ha word hw direction).source q
      r * rate ≤ src.precision * src.costLower := by
  obtain ⟨ρ, common, eq, term⟩ := origin
  have rr : r ≤ ρ := by
    rw [eq]
    linarith [B.joinReserve_lt_one]
  refine ⟨?_, ?_⟩
  · rw [common]
    exact mul_le_mul_of_nonneg_right rr B.sourcePrecision_positive.le
  intro i sign j α ha word hw direction q
  obtain ⟨a, _, _, _, _, _, physical⟩ := retainedOrigin_product (term i sign j α ha word hw direction q)
  dsimp only
  rw [physical]
  exact (mul_le_mul_of_nonneg_right rr rate0).trans (mul_le_mul_of_nonneg_left (paid a) (r0.trans rr))

#print axioms HasMeasuredSourceFloor.of_precision
#print axioms retainedOrigin_product
#print axioms retainedTailOrigins_measuredFloor

end Hilbert16.CleanRoom
