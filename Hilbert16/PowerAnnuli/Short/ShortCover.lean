import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.SimpleZero.Ops
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.Engines
import Hilbert16.PowerAnnuli.Short.ShortActual
import Hilbert16.PowerAnnuli.Short.ShortCompact
import Hilbert16.PowerAnnuli.Short.ShortPresentation
import Hilbert16.PowerAnnuli.Short.ShortRealized
import Hilbert16.PowerAnnuli.Short.ShortSubarc
import Hilbert16.PowerAnnuli.Short.StepFlow
import Hilbert16.TerminalAnnuli.AnnulusData
/-!
# Short passages of annuli with time power one

Subarcs of bounded logarithmic length, bounded coefficient and bounded state
ratio are represented by finitely many short annular letters: the compact set
of their arguments lies in the domain of the step-chain transfer and is
covered by finitely many balls with doubled room; one letter for each pair of
literal charts and each ball. The tolerance depends only on the frame.
Source: 10-terminal.tex:76-95, 160-194.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.BoxKernels Set Filter Metric
open scoped Topology

/-- A frame bound for the profile exponentials `exp(2|a| + 2|β|)`. -/
def frameExpBound (F : TerminalAnalyticFrame) : ℝ :=
  1 + ∑ q ∈ F.profilePowers, Real.exp (2 * |(q.1 : ℝ)| + 2 * |(q.2 : ℝ)|)

theorem frameExpBound_pos (F : TerminalAnalyticFrame) : 0 < frameExpBound F := by
  unfold frameExpBound
  have : 0 ≤ ∑ q ∈ F.profilePowers, Real.exp (2 * |(q.1 : ℝ)| + 2 * |(q.2 : ℝ)|) :=
    Finset.sum_nonneg fun q _ => (Real.exp_pos _).le
  linarith

theorem le_frameExpBound (F : TerminalAnalyticFrame) {q : ℚ × ℚ} (hq : q ∈ F.profilePowers) :
    Real.exp (2 * |(q.1 : ℝ)| + 2 * |(q.2 : ℝ)|) ≤ frameExpBound F := by
  unfold frameExpBound
  have := Finset.single_le_sum (f := fun q : ℚ × ℚ => Real.exp (2 * |(q.1 : ℝ)| + 2 * |(q.2 : ℝ)|))
    (fun q _ => (Real.exp_pos _).le) hq
  linarith

/-- A step count making the steps of a short passage small. -/
theorem exists_step_count {Λ X : ℝ} (hΛ : 0 < Λ) (hX : 0 ≤ X) :
    ∃ n : ℕ, 0 < n ∧ Λ ≤ n ∧ Λ / n * X < 1 / 2 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (Λ * (1 + 2 * X))
  have hpos : (0 : ℝ) < Λ * (1 + 2 * X) := by positivity
  have hnR : (0 : ℝ) < n := lt_trans hpos hn
  refine ⟨n, by exact_mod_cast hnR, ?_, ?_⟩
  · nlinarith
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hnR]
    nlinarith

theorem annulus_short_cover_proof (F : TerminalAnalyticFrame) :
    ∃ η : ℝ, 0 < η ∧ ∀ {d a : ℕ} {A : PolynomialFieldFamily d a}
      {P : ScalarIdentityPiece A} {ε : ℝ}, 0 < ε → ε ≤ η →
      ∀ N : AnnulusData P ε, N.FitsFrame F → N.clockPower = 1 →
        Hilbert16.Blueprint.LiteralChartPresentation P → ∀ Λ B R : ℝ, 0 < Λ → 0 < B → 1 ≤ R →
        CoversClass P (ShortClass N Λ B R) := by
  have hK := frameExpBound_pos F
  have hroom := F.room_positive
  refine ⟨min 1 (F.room / (4 * frameExpBound F)), lt_min one_pos (by positivity), ?_⟩
  intro d a A P ε hε hη N hfit hc L0 Λ B R hΛ hB hR
  have hε1 : ε ≤ 1 := le_trans hη (min_le_left _ _)
  have hε2 : ε ≤ F.room / (4 * frameExpBound F) := le_trans hη (min_le_right _ _)
  set S := stepDataOf N with hS
  have hRad : F.room ≤ N.factor.radius := hfit.2.1.2.2
  have hεr : ∀ j, ε * Real.exp (2 * |S.a j| + 2 * |S.β j|) < S.radius / 2 := by
    intro j
    have hq := hfit.1.2 j
    have hle := le_frameExpBound F hq
    have h1 : ε * Real.exp (2 * |S.a j| + 2 * |S.β j|) ≤ ε * frameExpBound F :=
      mul_le_mul_of_nonneg_left hle hε.le
    have h2 : ε * frameExpBound F ≤ F.room / 4 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
      have := (le_div_iff₀ (by positivity : 0 < 4 * frameExpBound F)).mp hε2
      linarith
    have h3 : F.room / 4 < S.radius / 2 := by
      show F.room / 4 < N.factor.radius / 2
      linarith
    linarith
  obtain ⟨M, hM⟩ := N.ordinary_bound
  set B₁ := B * Real.exp (Λ + |S.e| * Real.log R) with hB₁
  have hB₁0 : 0 ≤ B₁ := by positivity
  obtain ⟨n, hn, hΛn, hsmall⟩ := exists_step_count hΛ
    (by have := S.field.bound_positive; positivity :
      0 ≤ B₁ * Real.exp (2 + 2 * |S.e|) * S.field.bound)
  have hBn : Λ / n * B₁ * Real.exp (2 + 2 * |S.e|) * S.field.bound < 1 / 2 := by
    have : Λ / n * B₁ * Real.exp (2 + 2 * |S.e|) * S.field.bound =
        Λ / n * (B₁ * Real.exp (2 + 2 * |S.e|) * S.field.bound) := by ring
    rw [this]; exact hsmall
  have hKc := S.isCompact_boundSet (Λ := Λ) (B := B) (M := M) hn hΛn hBn hεr n
  have hKsub := S.boundSet_sub_opDom (Λ := Λ) (B := B) (M := M) hn hΛn hBn hεr
  obtain ⟨nb, c, ρ, hρ, h2ρ, hcov⟩ := exists_dom_ball_cover hKc (S.opDom_open n) hKsub
  set op : Fin nb → BoundedAnalyticOperation (1 + 1 + N.profiles.count + N.factor.ordinaryCount) :=
    fun b => opOn (S.opValue n) (S.opValue_analytic n) (c b) (ρ b) (hρ b) (h2ρ b) with hop
  refine ⟨((Finset.univ : Finset (Fin L0.count × Fin L0.count × Fin nb)).toList.map
    fun x => annShortLetter L0 x.1 x.2.1 N (op x.2.2)), ?_⟩
  intro V curve start finish hs hcl
  have hV := hs.degree
  have hst : start ∈ Icc start finish := left_mem_Icc.mpr hs.ordered.le
  have hfi : finish ∈ Icc start finish := right_mem_Icc.mpr hs.ordered.le
  have hreg := hs.admissible
  obtain ⟨hmem, -⟩ := short_realized N hc hε1 hR hM hn hΛn hBn hεr V curve start finish hs hcl
  obtain ⟨b, hb⟩ := hcov _ hmem
  obtain ⟨i, hi⟩ := L0.covered V hV (curve start) (hreg start hst)
  obtain ⟨j, hj⟩ := L0.covered V hV (curve finish) (hreg finish hfi)
  refine ⟨annShortLetter L0 i j N (op b), ?_, ?_⟩
  · apply List.mem_map.mpr
    exact ⟨(i, j, b), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
  · have hargs := annArgs_actual L0 N V hV i j (curve start) (curve finish) (hreg start hst)
      (hreg finish hfi) hi hj
    have hbase : Fin.append (annLetterParam L0 N V) (endpointPair (curve start) (curve finish)) ∈
        annBase L0 i j N.statePower N.profiles.clockPower N.profiles.statePower (op b) := by
      refine ⟨⟨(chartSet_ann_iff L0 N V i j _ _).mpr ⟨hi, hj⟩, ?_, ?_, ?_⟩, ?_⟩
      · rw [rdClockL_ann L0 N V hV i _ _ (hreg start hst) hi]
        exact P.positive_clock _ (hreg start hst)
      · rw [rdStateL_ann L0 N V hV i _ _ (hreg start hst) hi]
        exact N.positive_state _ (hreg start hst)
      · rw [rdClockR_ann L0 N V hV j _ _ (hreg finish hfi) hj]
        exact P.positive_clock _ (hreg finish hfi)
      · show annArgs L0 i j N.statePower N.profiles.clockPower N.profiles.statePower _ ∈
          ball (op b).center (op b).radius
        rw [hargs]
        exact hb
    exact ann_short_terminal_subarc L0 i j N hc hn (op b) rfl
      (fun x hx => h2ρ b (ball_subset_ball (by show ρ b ≤ 2 * ρ b; linarith [hρ b]) hx))
      V curve start finish hs hbase

end Hilbert16.PowerAnnuli
