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
import Hilbert16.PowerAnnuli.Large.LargeActual
import Hilbert16.PowerAnnuli.Large.LargeCompact
import Hilbert16.PowerAnnuli.Large.LargePresentation
import Hilbert16.PowerAnnuli.Large.LargeSubarc
import Hilbert16.PowerAnnuli.Short.ShortActual
import Hilbert16.PowerAnnuli.Short.ShortCover
import Hilbert16.PowerAnnuli.Short.ShortPresentation
import Hilbert16.PowerAnnuli.Short.ShortSubarc
import Hilbert16.PowerAnnuli.Short.StepFlow
import Hilbert16.TerminalAnnuli.AnnulusData
/-!
# Large weights with bounded ratio and bounded increment

For annulus data `Du = A T u F(X)` and subarcs whose end weights `|A| T` are
at least a positive cut, have ratio at most `R` and difference at most `K`,
the product steps of the passage are small and their number is fixed by
`R`, `K` and the frame, so finitely many large-weight letters suffice.
Source: 10-terminal.tex:519-530.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.BoxKernels Set Filter Metric
open scoped Topology

/-- Large-weight subarcs with bounded end-weight ratio and bounded weight
increment are represented by finitely many large-weight annular letters: the
compact set of their arguments lies in the domain of the product-step-chain
transfer and is covered by finitely many balls with doubled room; one letter
for each pair of literal charts and each ball. The tolerance depends only on
the frame. Source: 10-terminal.tex:519-530. -/
theorem annulus_large_short_cover (F : TerminalAnalyticFrame) :
    ∃ η : ℝ, 0 < η ∧ ∀ {d a : ℕ} {A : PolynomialFieldFamily d a}
      {P : ScalarIdentityPiece A} {ε : ℝ}, 0 < ε → ε ≤ η →
      ∀ N : AnnulusData P ε, N.FitsFrame F → N.clockPower = 1 → N.statePower = 1 →
        Hilbert16.Blueprint.LiteralChartPresentation P → ∀ C R K : ℝ, 0 < C → 1 ≤ R → 0 ≤ K →
        CoversClass P (LargeShortClass N C R K) := by
  have hK := frameExpBound_pos F
  have hroom := F.room_positive
  refine ⟨min 1 (F.room / (4 * frameExpBound F)), lt_min one_pos (by positivity), ?_⟩
  intro d a A P ε hε hη N hfit hc hm L0 C R K hC hR hK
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
  have hE := S.field.bound_positive
  obtain ⟨n, hnX⟩ := exists_nat_gt (1 + Real.log R +
    2 * (R ^ 2 * K * Real.exp (2 + 2 * |S.e|) * S.field.bound))
  have hX0 : 0 ≤ R ^ 2 * K * Real.exp (2 + 2 * |S.e|) * S.field.bound := by positivity
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
  have hnR : (0 : ℝ) < n := by linarith
  have hn : 0 < n := by exact_mod_cast hnR
  have hΛn : Real.log R ≤ n := by linarith
  have hBn : R ^ 2 * K / n * Real.exp (2 + 2 * |S.e|) * S.field.bound < 1 / 2 := by
    have : R ^ 2 * K / n * Real.exp (2 + 2 * |S.e|) * S.field.bound =
        (R ^ 2 * K * Real.exp (2 + 2 * |S.e|) * S.field.bound) / n := by ring
    rw [this, div_lt_iff₀ hnR]
    linarith
  have hKc := S.isCompact_pboundSet (Λ := Real.log R) (B := K) (M := M) hn hΛn hBn hεr n
  have hKsub := S.pboundSet_sub_popDom (Λ := Real.log R) (B := K) (M := M) hn hΛn hBn hεr
  obtain ⟨nb, c, ρ, hρ, h2ρ, hcov⟩ := exists_dom_ball_cover hKc (S.popDom_open n) hKsub
  set op : Fin nb → BoundedAnalyticOperation (1 + 1 + N.profiles.count + N.factor.ordinaryCount) :=
    fun b => opOn (S.popValue n) (S.popValue_analytic n) (c b) (ρ b) (hρ b) (h2ρ b) with hop
  refine ⟨((Finset.univ : Finset (Fin L0.count × Fin L0.count × Fin nb)).toList.map
    fun x => annLargeLetter L0 x.1 x.2.1 N (op x.2.2)), ?_⟩
  intro V curve start finish hs hcl
  have hV := hs.degree
  have hst : start ∈ Icc start finish := left_mem_Icc.mpr hs.ordered.le
  have hfi : finish ∈ Icc start finish := right_mem_Icc.mpr hs.ordered.le
  have hreg := hs.admissible
  obtain ⟨hmem, -⟩ := large_realized N hc hm hε1 hC hR hM hn hΛn hBn hεr V curve start finish hs hcl
  obtain ⟨b, hb⟩ := hcov _ hmem
  obtain ⟨i, hi⟩ := L0.covered V hV (curve start) (hreg start hst)
  obtain ⟨j, hj⟩ := L0.covered V hV (curve finish) (hreg finish hfi)
  refine ⟨annLargeLetter L0 i j N (op b), ?_, ?_⟩
  · apply List.mem_map.mpr
    exact ⟨(i, j, b), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
  · have hargs := lgArgs_actual L0 N V hV i j (curve start) (curve finish) (hreg start hst)
      (hreg finish hfi) hi hj
    have hbase : Fin.append (annLetterParam L0 N V) (endpointPair (curve start) (curve finish)) ∈
        lgBase L0 i j N.profiles.clockPower N.profiles.statePower (op b) := by
      refine ⟨⟨(chartSet_ann_iff L0 N V i j _ _).mpr ⟨hi, hj⟩, ?_, ?_, ?_⟩, ?_⟩
      · rw [rdClockL_ann L0 N V hV i _ _ (hreg start hst) hi]
        exact P.positive_clock _ (hreg start hst)
      · rw [rdStateL_ann L0 N V hV i _ _ (hreg start hst) hi]
        exact N.positive_state _ (hreg start hst)
      · rw [rdClockR_ann L0 N V hV j _ _ (hreg finish hfi) hj]
        exact P.positive_clock _ (hreg finish hfi)
      · show lgArgs L0 i j N.profiles.clockPower N.profiles.statePower _ ∈
          ball (op b).center (op b).radius
        rw [hargs]
        exact hb
    exact lg_terminal_subarc L0 i j N hc hm hn (op b) rfl
      (fun x hx => h2ρ b (ball_subset_ball (by show ρ b ≤ 2 * ρ b; linarith [hρ b]) hx))
      V curve start finish hs hbase

end Hilbert16.PowerAnnuli
