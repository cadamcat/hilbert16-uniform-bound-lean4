import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.RetainedSourceProduct
import Hilbert16.Blueprint.Pending.TailSourceMultipliers
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRetainedSourceFloor
import Hilbert16.IndependentDerivatives.SourceControls.Pending.RetainedProductTerm
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.Tails
/-! # The physical rate of a product contribution

The selection of the product term also retains the common measured rate
of its source. In the estimate the reserve and the multiplier fraction
can compensate each other, for a cutoff as well as a join.
Source: 03-separation.tex:174–205; 04-calculus.tex:407–429,513–527.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b}
  {V : PacketAtlas Tag F n b} {ι : Type}
  {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {L : ∀ i, TailEvalOn R V (E i)} {B : DifferentiatedPacketBounds A E}

/-- The selected contribution carries the actual relative source
factor given by the input reply's reserve. -/
def productRetainsReserve {i : ι} {sign : Bool} {j : Fin m} {H : RateThreshold m}
    {prec bound reserve : ℝ} {track : ℝ → Prop}
    (t : ProductContribution B i sign j H prec bound reserve track) : Prop :=
  ∀ θ, track θ → ∃ a : PacketSourceIndex B.toUniformPacketBounds,
    a.member = i ∧ a.sign = sign ∧ a.band = j ∧
    HEq t.source.mechanism a.term.mechanism ∧ t.source.cost = a.term.cost ∧
    θ * B.joinReserve * a.term.precision ≤ t.source.precision ∧
    θ * B.joinReserve * a.term.costLower ≤ t.source.costLower ∧
    ∀ z, t.source.value z ≠ 0 → z ∈ a.active

/-- Use the selected term of the numerical product bounds, with the
physical source rate computed on that very term. -/
theorem exists_measured_product_contribution
    (X : TailLabelBoundsOn R V A E B L)
    {i : ι} {sign : Bool} {j : Fin m} {α : Space j.val}
    {ha : R.RequestedMainLabel sign ⟨j.castSucc, α⟩}
    {word : List (ComplexDerivativeSlot (n+k))} {hw : word ∈ R.derivatives}
    {dir : DefectDirection (n+k)} (q : Fin (X.sources i sign j α ha word hw dir).count)
    (D : Set ℂ)
    (hD : D ⊆ ((A.test i).onTail R (L i).room).mainRegion R X.threshold sign j α)
    (f : ℂ → ℂ) {keep K prec bound reserve : ℝ}
    (hhalf : (1 / 2 : ℝ) ≤ keep) (hkeep : keep ≤ 1) (reserveKeep : B.joinReserve ≤ keep)
    (hp : prec ≤ keep * X.sourcePrecision)
    (hb : X.constant * Real.exp K ≤ bound)
    (loss : SourceMultiplierBound
      (sourceOnUse D ((X.sources i sign j α ha word hw dir).source q)) f keep K)
    {H : RateThreshold m} (ready : ∀ u, H.Ready (A.test i).path u → X.threshold.Ready (A.test i).path u)
    {track : ℝ → Prop} (tracked : ∀ θ, track θ → TailSourceFactorOutput B X θ)
    {r : ℝ} (hr : r ≤ reserve * keep)
    (hjoin : ∀ θ, TailSourceFactorOutput B X θ → SelectedJoinReserve X r)
    {rate : ℝ} (ratePaid : rate ≤ r * (((X.sources i sign j α ha word hw dir).source q).precision *
      ((X.sources i sign j α ha word hw dir).source q).costLower)) :
    ∃ t : ProductContribution B i sign j H prec bound reserve track,
      rate ≤ reserve * (t.source.precision * t.source.costLower) ∧
      productRetainsReserve t ∧ ∀ z ∈ D, t.source.value z =
        f z * ((X.sources i sign j α ha word hw dir).source q).value z := by
  let U := X.sources i sign j α ha word hw dir
  let s := U.source q
  have hk : 0 < keep := by linarith
  obtain ⟨v, hmech, hval, hcost, hlower, hprec, hpre⟩ :=
    (sourceOnUse D s).retainedProduct f keep hk hkeep K loss
  change v.mechanism = s.mechanism at hmech
  change v.cost = s.cost at hcost
  change v.costLower = s.costLower at hlower
  change v.precision = keep * s.precision at hprec
  change v.prefactor = s.prefactor * Real.exp K at hpre
  have active : ∀ z, v.value z ≠ 0 → z ∈ U.active q := by
    intro z hz
    rw [hval] at hz
    obtain ⟨h, hv⟩ := sourceOnUse_active D s (mul_ne_zero_iff.mp hz).2
    exact ⟨hD h, hv⟩
  refine ⟨{ cutoff := U.cutoff q
            source := sourceAtThreshold v ready
            precision := ?_
            prefactor := ?_
            costLower := ?_
            retained := ?_
            join := ?_ }, ?_, ?_, ?_⟩
  · change prec ≤ v.precision
    rw [hprec]
    exact hp.trans (mul_le_mul_of_nonneg_left (X.source_precision i sign j α ha word hw dir q) hk.le)
  · change v.prefactor ≤ bound
    rw [hpre]
    exact (mul_le_mul_of_nonneg_right (X.source_prefactor i sign j α ha word hw dir q) (Real.exp_pos K).le).trans hb
  · change prec ≤ v.costLower
    rw [hlower]
    exact (hp.trans (mul_le_of_le_one_left X.sourcePrecision_positive.le hkeep)).trans
      (X.source_cost i sign j α ha word hw dir q)
  · intro θ hθ
    have hx := tracked θ hθ
    obtain ⟨a, hi, hs, hj, hm, hc, hp', hl, ha'⟩ :=
      hx.sources_retained i sign j α ha word hw dir q
    refine ⟨a, hi, hs, hj, ?_, hcost.trans hc, ?_, ?_, fun z hz => ha' (active z hz)⟩
    · change HEq v.mechanism a.term.mechanism
      rw [hmech]
      exact hm
    · change _ ≤ v.precision
      rw [hprec]
      calc
        _ = 1 / 2 * (θ * a.term.precision) := by ring
        _ ≤ 1 / 2 * s.precision := mul_le_mul_of_nonneg_left hp' (by norm_num)
        _ ≤ keep * s.precision := mul_le_mul_of_nonneg_right hhalf s.precision_positive.le
    · change _ ≤ v.costLower
      rw [hlower]
      exact (mul_le_mul_of_nonneg_right (half_le_self hx.factor_nonnegative)
        a.term.costLower_positive.le).trans hl
  · intro θ hθ p hm
    change v.mechanism.joinIndex = some p at hm
    rw [hmech] at hm
    obtain ⟨a, hidx, hi, hs, hj, hact, hmargin⟩ :=
      hjoin θ (tracked θ hθ) i sign j α ha word hw dir q p hm
    refine ⟨a, hidx, hi, hs, hj, fun z hz => hact (active z hz), ?_⟩
    change _ ≤ reserve * (v.precision * v.costLower)
    rw [hprec, hlower]
    calc
      _ ≤ r * (s.precision * s.costLower) := hmargin
      _ ≤ reserve * keep * (s.precision * s.costLower) :=
        mul_le_mul_of_nonneg_right hr (mul_pos s.precision_positive s.costLower_positive).le
      _ = reserve * (keep * s.precision * s.costLower) := by ring
  · change rate ≤ reserve * (v.precision * v.costLower)
    rw [hprec, hlower]
    calc
      _ ≤ r * (s.precision * s.costLower) := ratePaid
      _ ≤ reserve * keep * (s.precision * s.costLower) :=
        mul_le_mul_of_nonneg_right hr (mul_pos s.precision_positive s.costLower_positive).le
      _ = reserve * (keep * s.precision * s.costLower) := by ring
  · intro θ hθ
    have hx := tracked θ hθ
    obtain ⟨a, hi, hs, hj, hm, hc, hp', hl, ha⟩ :=
      hx.sources_retained i sign j α ha word hw dir q
    refine ⟨a, hi, hs, hj, ?_, hcost.trans hc, ?_, ?_, fun z hz => ha (active z hz)⟩
    · change HEq v.mechanism a.term.mechanism
      rw [hmech]
      exact hm
    · change _ ≤ v.precision
      rw [hprec]
      calc
        _ = B.joinReserve * (θ * a.term.precision) := by ring
        _ ≤ B.joinReserve * s.precision := mul_le_mul_of_nonneg_left hp' B.joinReserve_positive.le
        _ ≤ keep * s.precision := mul_le_mul_of_nonneg_right reserveKeep s.precision_positive.le
    · change _ ≤ v.costLower
      rw [hlower]
      calc
        _ = B.joinReserve * (θ * a.term.costLower) := by ring
        _ ≤ B.joinReserve * s.costLower := mul_le_mul_of_nonneg_left hl B.joinReserve_positive.le
        _ ≤ s.costLower := mul_le_of_le_one_left s.costLower_positive.le B.joinReserve_lt_one.le
  · intro z hz
    change v.value z = f z * s.value z
    exact (congrFun hval z).trans (congrArg (f z * ·) (sourceOnUse_value D s hz))

#print axioms exists_measured_product_contribution

end Hilbert16.CleanRoom
