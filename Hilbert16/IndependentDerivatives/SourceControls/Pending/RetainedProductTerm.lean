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
import Hilbert16.IndependentDerivatives.SourceControls.Pending.MultiplierControl
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.Tails
/-! # The two source certificates through a single product term

Source: 03-separation.tex:174–205 and 04-calculus.tex:407–429.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b}
  {V : PacketAtlas Tag F n b} {ι : Type}
  {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {L : ∀ i, TailEvalOn R V (E i)} {B : DifferentiatedPacketBounds A E}

/-- A reserve for a single chosen list of joins. This bound is required
only when the list is retained from the input.
Source: 03-separation.tex:187–205 and 04-calculus.tex:417–429. -/
def SelectedJoinReserve (X : TailLabelBoundsOn R V A E B L) (r : ℝ) : Prop :=
  ∀ i sign j α ha word hw direction q (p : Fin m),
    ((X.sources i sign j α ha word hw direction).source q).mechanism.joinIndex = some p →
    ∃ s : PacketSourceIndex B.toUniformPacketBounds,
      s.term.mechanism.joinIndex = some p ∧
      s.member = i ∧ s.sign = sign ∧ s.band = j ∧
      (X.sources i sign j α ha word hw direction).active q ⊆ s.active ∧
      B.joinReserve * (s.term.precision * s.term.costLower) ≤
        r * (((X.sources i sign j α ha word hw direction).source q).precision *
          ((X.sources i sign j α ha word hw direction).source q).costLower)

/-- The reserve is independent of the lower factor subsequently read
from a certificate for this same list. A list without a certificate
makes no claim about retention of joins.
Source: 03-separation.tex:187–205 and 04-calculus.tex:417–429. -/
theorem exists_selected_join_reserve (X : TailLabelBoundsOn R V A E B L) :
    ∃ r : ℝ, B.joinReserve ≤ r ∧ r < 1 ∧
      ∀ θ, TailSourceFactorOutput B X θ → SelectedJoinReserve X r := by
  by_cases h : ∃ θ, TailSourceFactorOutput B X θ
  · obtain ⟨_, hx⟩ := h
    obtain ⟨r, hr, h1, hj⟩ := hx.reserve_dominates
    exact ⟨r, hr, h1, fun _ _ => hj⟩
  · exact ⟨B.joinReserve, le_rfl, B.joinReserve_lt_one, fun θ hθ => (h ⟨θ, hθ⟩).elim⟩

/-- A single summand in the product rule. Each term keeps its own
cutoff evaluation and is zero outside the region of its use.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–429. -/
structure ProductContribution (B : DifferentiatedPacketBounds A E) (i : ι)
    (sign : Bool) (j : Fin m) (H : RateThreshold m) (prec bound reserve : ℝ)
    (track : ℝ → Prop) where
  cutoff : LocalTailCutoff (E i)
  source : PacketSource
    { E i with cutoffDomain := fun c => (cutoff c).1, cutoff := fun c => (cutoff c).2 } sign j H
  precision : prec ≤ source.precision
  prefactor : source.prefactor ≤ bound
  costLower : prec ≤ source.costLower
  /-- Retain the activity and the same cost of an original term where
  the two inputs give selected source certificates.
  Source: 03-separation.tex:174–205 and 04-calculus.tex:407–415. -/
  retained : ∀ θ, track θ → ∃ a : PacketSourceIndex B.toUniformPacketBounds,
    a.member = i ∧ a.sign = sign ∧ a.band = j ∧
    HEq source.mechanism a.term.mechanism ∧ source.cost = a.term.cost ∧
    θ / 2 * a.term.precision ≤ source.precision ∧
    θ / 2 * a.term.costLower ≤ source.costLower ∧
    ∀ z, source.value z ≠ 0 → z ∈ a.active
  /-- The single selected reserve leaves room to absorb later rates.
  Source: 04-calculus.tex:417–429. -/
  join : ∀ θ, track θ → ∀ p : Fin m, source.mechanism.joinIndex = some p →
    ∃ a : PacketSourceIndex B.toUniformPacketBounds,
      a.term.mechanism.joinIndex = some p ∧
      a.member = i ∧ a.sign = sign ∧ a.band = j ∧
      (∀ z, source.value z ≠ 0 → z ∈ a.active) ∧
      B.joinReserve * (a.term.precision * a.term.costLower) ≤
        reserve * (source.precision * source.costLower)

/-- Use the given multiplier only where this source is needed. The
remaining precision exceeds the input join reserve, so the new reserve
can be chosen below one. The estimate uses the original cutoff evaluation.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–429. -/
theorem exists_product_contribution
    (X : TailLabelBoundsOn R V A E B L)
    {i : ι} {sign : Bool} {j : Fin m} {α : Space j.val}
    {ha : R.RequestedMainLabel sign ⟨j.castSucc, α⟩}
    {word : List (ComplexDerivativeSlot (n+k))} {hw : word ∈ R.derivatives}
    {dir : DefectDirection (n+k)} (q : Fin (X.sources i sign j α ha word hw dir).count)
    (D : Set ℂ)
    (hD : D ⊆ ((A.test i).onTail R (L i).room).mainRegion R X.threshold sign j α)
    (f : ℂ → ℂ) {keep K prec bound reserve : ℝ}
    (hhalf : (1 / 2 : ℝ) ≤ keep) (hkeep : keep ≤ 1)
    (hp : prec ≤ keep * X.sourcePrecision)
    (hb : X.constant * Real.exp K ≤ bound)
    (loss : SourceMultiplierBound
      (sourceOnUse D ((X.sources i sign j α ha word hw dir).source q)) f keep K)
    {H : RateThreshold m} (ready : ∀ u, H.Ready (A.test i).path u → X.threshold.Ready (A.test i).path u)
    {track : ℝ → Prop} (tracked : ∀ θ, track θ → TailSourceFactorOutput B X θ)
    {r : ℝ} (hr : r ≤ reserve * keep)
    (hjoin : ∀ θ, TailSourceFactorOutput B X θ → SelectedJoinReserve X r) :
    ∃ t : ProductContribution B i sign j H prec bound reserve track,
      ∀ z ∈ D, t.source.value z =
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
            join := ?_ }, ?_⟩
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
  · intro z hz
    change v.value z = f z * s.value z
    exact (congrFun hval z).trans (congrArg (f z * ·) (sourceOnUse_value D s hz))

end Hilbert16.IndependentDerivatives
