import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.ChartRoomThresholds
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LeadFringeClock
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.ChartRestriction
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.RestrictClockBound
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableClockPrimary
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableNodesPos
import Hilbert16.OneRateLayers.Stable.Dispersal.StableBoxRoom
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.Separation.GoodPhase
set_option maxHeartbeats 1200000

/-!
# The clock on the fringe of the leading band

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/- Proof sketch. Write `i := stableLeadNode A`, `Z_l := ((T.test r).geometry.determination sign i).scale l z`, which
equals `flagScales (stableChartExtension A) (input z) l` on the room (`flagScales_input_eq_scale`, chart backgrounds
from `chartBackground_of_evaluation` applied to `seed r`). Clock: `q = A₀ Z_i + ∑_{l > i} c_l Z_l + o` with
`‖o‖ ≤ K₀` on the plan room (`StableChartData.exists_restrict_clock_bound`, `fitPlanRoom_inside`) and all clock
nodes `≥ i` (`positive_leading`). (1) `Re q ≥ A₀ (1 - 1/(4(1+B))) Re Z_i - K₀`, `B` the largest budget: `Re Z_l ≥ 0` (`retained_buffer`), and on the
fringe `sideWeight ∑_{l > i} Re Z_l ≤ Re Z_i` (`side_buffer`) with `sideWeight ≥ minimumSideWeight ≥
stableBudgetSideWeight A _ ≥ (2 + 2B)(2 + 4 ∑ |c_l / A₀|)` (`stableRequestPlan_budgetSideWeight`; the test geometry's side
weight bounds the request's), so `∑_{l>i} |c_l| Re Z_l ≤ A₀ Re Z_i / (4 (1 + B))`. (2)
`Re Z_i ≥ M` beyond a reference-log threshold (`inward_buffer`: `Re Z_i ≥ P.scale i / (C L_i^{s+1})`,
`P.scale i = exp L_i`, `C ≤ commonBound` of the controlled family, `s ≤ 4`). (3) `Re Z_i ≤ ‖Z_i‖ / M`: at the good
height `cos (Im f_i) = ε_i / Λ_i` (`good_equation`, `good_phase`); on the fringe the height is at least
`good - collarWidth` and the phase moves by at most `2 Λ_i collarWidth ≤ 2 C ε_i / Λ_i` below it (`angular_speed`,
`collar_width_upper`) while above it `cos` decreases; so `Re Z_i / ‖Z_i‖ = cos (Im f_i) ≤ (1 + 2C) ε_i / Λ_i ≤ 1/M`
beyond a rate threshold (`real_rate_bounds`: `Λ_i ≥ L_i / C`). (4) `‖q‖ ≥ (A₀/2) ‖Z_i‖`: `‖Z_l‖ / ‖Z_i‖ =
exp (Re f_l - Re f_i) ≤ exp (-(L_i - L_l) + 2 error)` (`angular_real`), small beyond gap thresholds (`allGapComparisons`
in the plan comparisons, `hT`). (5) The sector: `slope · log ‖q‖ ≤ slope (log (C ‖Z_i‖)) ≤ slope (L_i + C)` and
`Re q ≥ (A₀/2) e^{L_i}/(C L_i^5) - K₀` dominate any `threshold` and `slope` beyond a reference-log threshold
(`exists_log_absorb`). All thresholds are reference-log or gap comparisons of the plan, hence of `T` (`hT`). -/
/-- The ordinary part of a packet input is the ordinary test value. -/
private theorem complexOrdinaryPart_packetInput {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (T : PacketTest F n b R) (z : ℂ) :
    complexOrdinaryPart (T.input z) = T.ordinary.value z := by
  funext j
  simp [complexOrdinaryPart, PacketTest.input, Fin.append_left]

private theorem stable_flagScaleVector_eq_fixed {m k : ℕ} (F : FlagSignature m k)
    (background : ComplexSpace m) (free : ComplexSpace k) (Z : Fin m → ℂ)
    (hfixed : flagScaleStep F background free Z = Z) :
    flagScaleVector F background free = Z := by
  classical
  unfold flagScaleVector
  funext i
  have hcoord : ∀ μ v, ∀ hv : v < m, m - v = μ → ∀ d, μ ≤ d →
      ((flagScaleStep F background free)^[d] 0) ⟨v, hv⟩ = Z ⟨v, hv⟩ := by
    intro μ
    induction μ using Nat.strong_induction_on with
    | h μ ih =>
      intro v hv hmeasure d hd
      cases d with
      | zero => omega
      | succ d' =>
        rw [Function.iterate_succ_apply']
        by_cases hfree : (⟨v, hv⟩ : Fin m) ∈ Set.range F.freeNode
        · have hfix := congrFun hfixed (⟨v, hv⟩ : Fin m)
          simpa [flagScaleStep, hfree] using hfix
        · have hsum :
              (∑ j, (F.coefficient ⟨v, hv⟩ j : ℂ) *
                  (((flagScaleStep F background free)^[d'] 0) j)) =
                (∑ j, (F.coefficient ⟨v, hv⟩ j : ℂ) * Z j) := by
            apply Finset.sum_congr rfl
            intro j hj
            by_cases hzero : F.coefficient ⟨v, hv⟩ j = 0
            · simp [hzero]
            · have hlt : v < j.val := by
                by_contra hn
                have hle : j.val ≤ v := Nat.le_of_not_gt hn
                have htri := F.triangular ⟨v, hv⟩ j (Fin.le_iff_val_le_val.mpr hle)
                exact hzero htri
              have hstep : m - j.val ≤ d' := by omega
              have hmeasure' : m - j.val < μ := by omega
              have hrec := ih (m - j.val) hmeasure' j.val j.isLt rfl d' hstep
              rw [hrec]
          have hfix := congrFun hfixed (⟨v, hv⟩ : Fin m)
          simpa [flagScaleStep, hfree, hsum] using hfix
  exact hcoord (m - i.val) i.val i.isLt rfl m (by omega)

private theorem stable_flagScales_input_eq_scale {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R : PacketRequest m n k b} (T : PacketTest F n b R) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain)
    (hbg : ∀ l, (T.geometry.determination sign j).background z l =
      E.background (T.ordinary.value z) l) (i : Fin m) :
    flagScales E (T.input z) i = (T.geometry.determination sign j).scale i z := by
  classical
  let D₀ := T.geometry.determination sign j
  let Bg := E.background (T.ordinary.value z)
  let X := complexFreePart (T.input z)
  let Z : Fin m → ℂ := fun l => D₀.scale l z
  have hdom : z ∈ D₀.domain := T.geometry.domain_inside sign j hz
  have hfree : ∀ l, Z (F.freeNode l) = X l := by
    intro l
    change Complex.exp (D₀.logarithm (F.freeNode l) z) =
      (complexFreePart (T.input z)) l
    rw [D₀.free_identity z hdom l]
    simp [complexFreePart, PacketTest.input]
  have hdep : ∀ i, i ∉ Set.range F.freeNode →
      Complex.exp (∑ l, (F.coefficient i l : ℂ) * Z l + Bg i) = Z i := by
    intro i hfreei
    change Complex.exp (∑ l, (F.coefficient i l : ℂ) *
      Complex.exp (D₀.logarithm l z) + E.background (T.ordinary.value z) i) =
        Complex.exp (D₀.logarithm i z)
    rw [← hbg i, ← D₀.dependency_identity z hdom i hfreei]
  have hfixed : flagScaleStep F Bg X Z = Z := by
    funext i
    by_cases hnode : i ∈ Set.range F.freeNode
    · obtain ⟨l, hl⟩ := Set.mem_range.mp hnode
      have hchoose : Classical.choose (Set.mem_range.mp hnode) = l := by
        apply F.freeNode.injective
        calc
          F.freeNode (Classical.choose (Set.mem_range.mp hnode)) = i :=
            Classical.choose_spec (Set.mem_range.mp hnode)
          _ = F.freeNode l := hl.symm
      have hvalue : X l = Z i := by
        simpa [hl] using (hfree l).symm
      simpa [flagScaleStep, hnode, hchoose] using hvalue
    · simpa [flagScaleStep, hnode] using hdep i hnode
  have hvec := stable_flagScaleVector_eq_fixed F Bg X Z hfixed
  change flagScaleVector F (E.background (complexOrdinaryPart (T.input z)))
    (complexFreePart (T.input z)) i = D₀.scale i z
  rw [complexOrdinaryPart_packetInput T z]
  exact congrFun hvec i

private theorem stable_chartBackground_of_evaluation {a m n k : ℕ} {K : ScalarKernel a}
    {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    {S : StableSpec} {C : StableCertificate K S} {A : PrimitiveFlagMap (.stable S C) D}
    {word : List (Fin a)} {array : PairedArray m n b} {E : FlagChartExtension D}
    (J : FlagRawJet A word array E) (hm : 0 < m) {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (Ev : PacketEvaluation (J.toCore hm) T) :
    ∀ sign j z, z ∈ (T.geometry.room sign j).domain → ∀ l,
      (T.geometry.determination sign j).background z l = E.background (T.ordinary.value z) l := by
  intro sign j z hz l
  obtain ⟨W, r, hW, hzW, htag, hrep⟩ := (Ev.background sign j l).locally_represented z hz
  have hjet := (hrep z ⟨hzW, hz⟩).2 []
  have hvalue : ((J.toCore hm).background sign j l).value r (T.input z) =
      E.background (complexOrdinaryPart (T.input z)) l :=
    FlagRawJet.flagBackgroundRaw_zero l j.castSucc r (T.input z)
  calc
    (T.geometry.determination sign j).background z l = (Ev.background sign j l).jet [] z :=
      (Ev.background_identity sign j l z hz).symm
    _ = ((J.toCore hm).background sign j l).value r (T.input z) := by
      simpa only [complexIndependentJet] using hjet
    _ = E.background (complexOrdinaryPart (T.input z)) l := hvalue
    _ = E.background (T.ordinary.value z) l := by rw [complexOrdinaryPart_packetInput]

private theorem stable_mem_allGapComparisons {m : ℕ} {g : ℝ} {e : RateExpression m × ℝ} :
    e ∈ allGapComparisons m g ↔
      ∃ a b : Fin m, a < b ∧ e = (gapExpression a b, g) := by
  unfold allGapComparisons
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨a, b, h⟩
    split_ifs at h with hab
    · simp only [Option.some.injEq] at h
      exact ⟨a, b, hab, h.symm⟩
  · rintro ⟨a, b, hab, rfl⟩
    refine ⟨a, b, ?_⟩
    simp [hab]

private theorem stable_clockSector_of_bounds_five (a b K threshold slope : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (hK : 0 ≤ K) :
    ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ x : ℝ, T₀ ≤ x → ∀ q : ℂ,
      a * Real.exp x / (1 + x) ^ 5 - K ≤ q.re → ‖q‖ ≤ b * Real.exp x + K →
        q ∈ clockSector threshold slope := by
  let C₀ := b + K + 1
  let L₀ := |slope|
  let E₀ := L₀ * |Real.log C₀|
  let P₀ := L₀ + E₀ + |threshold| + K + 3
  let Q₀ := 32 * P₀ / a
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hP₀ : 0 < P₀ := by dsimp [P₀]; positivity
  have hQ₀ : 0 < Q₀ := by dsimp [Q₀]; positivity
  have hTend := Real.tendsto_exp_div_pow_atTop 7
  have hev : ∀ᶠ x : ℝ in atTop, Q₀ ≤ Real.exp x / x ^ 7 :=
    hTend.eventually_ge_atTop Q₀
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.1 hev
  let T₀ := max 1 T₁
  refine ⟨T₀, le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro x hx q hqre hqnorm
  have hx1 : 1 ≤ x := (le_max_left 1 T₁).trans hx
  have hx0 : 0 < x := by linarith
  have hrat : Q₀ ≤ Real.exp x / x ^ 7 := hT₁ x ((le_max_right 1 T₁).trans hx)
  have hden : (1 + x) ^ 5 ≤ 32 * x ^ 5 := by
    calc
      (1 + x) ^ 5 ≤ (2 * x) ^ 5 := by
        apply pow_le_pow_left₀ (by linarith) (by linarith) 5
      _ = 32 * x ^ 5 := by ring
  have hdiv : Real.exp x / (32 * x ^ 5) ≤ Real.exp x / (1 + x) ^ 5 :=
    div_le_div_of_nonneg_left (Real.exp_pos x).le (pow_pos (by positivity) 5) hden
  have hprod : P₀ * x ^ 2 ≤ a * Real.exp x / (1 + x) ^ 5 := by
    have hmul := mul_le_mul_of_nonneg_right hrat (show 0 ≤ a * x ^ 2 / 32 by positivity)
    have hleft : Q₀ * (a * x ^ 2 / 32) = P₀ * x ^ 2 := by
      dsimp [Q₀]
      field_simp [ne_of_gt ha]
    have hright : (Real.exp x / x ^ 7) * (a * x ^ 2 / 32) =
        a * (Real.exp x / (32 * x ^ 5)) := by
      field_simp [ne_of_gt hx0]
    calc
      P₀ * x ^ 2 = Q₀ * (a * x ^ 2 / 32) := hleft.symm
      _ ≤ (Real.exp x / x ^ 7) * (a * x ^ 2 / 32) := hmul
      _ = a * (Real.exp x / (32 * x ^ 5)) := hright
      _ ≤ a * (Real.exp x / (1 + x) ^ 5) :=
        mul_le_mul_of_nonneg_left hdiv ha.le
      _ = a * Real.exp x / (1 + x) ^ 5 := by ring
  have hx2 : x ≤ x ^ 2 := by nlinarith [sq_nonneg (x - 1)]
  have hP₀nn : 0 ≤ P₀ := le_of_lt hP₀
  have hlin : L₀ * x + E₀ + |threshold| + K + 2 ≤ P₀ * x := by
    dsimp [P₀, E₀, L₀]
    have hL : 0 ≤ |slope| := abs_nonneg slope
    have hE : 0 ≤ |slope| * |Real.log C₀| := mul_nonneg hL (abs_nonneg _)
    have hth : 0 ≤ |threshold| := abs_nonneg threshold
    nlinarith
  have hquad : P₀ * x ≤ P₀ * x ^ 2 := mul_le_mul_of_nonneg_left hx2 hP₀nn
  have hqlarge : L₀ * x + E₀ + |threshold| + 2 ≤ q.re := by
    have h := hqre
    dsimp [P₀] at hprod
    dsimp [L₀, E₀] at hlin ⊢
    linarith
  have hthreshold : threshold < q.re := by
    have := le_abs_self threshold
    dsimp [L₀, E₀] at hqlarge
    nlinarith [abs_nonneg slope, abs_nonneg (Real.log C₀)]
  have hqre1 : 1 ≤ q.re := by
    dsimp [L₀, E₀] at hqlarge
    have hterms : 0 ≤ |slope| * x + |slope| * |Real.log C₀| + |threshold| := by
      have := abs_nonneg slope
      have := abs_nonneg threshold
      have := abs_nonneg (Real.log C₀)
      positivity
    nlinarith
  have hnorm1 : 1 ≤ ‖q‖ := hqre1.trans (Complex.re_le_norm q)
  have hnormpos : 0 < ‖q‖ := zero_lt_one.trans_le hnorm1
  have hexp1 : 1 ≤ Real.exp x := Real.one_le_exp hx0.le
  have hnormub : ‖q‖ ≤ C₀ * Real.exp x := by
    calc
      ‖q‖ ≤ b * Real.exp x + K := hqnorm
      _ ≤ (b + K + 1) * Real.exp x := by nlinarith [hb, hK, hexp1]
      _ = C₀ * Real.exp x := by rfl
  have hlogub : Real.log ‖q‖ ≤ x + Real.log C₀ := by
    have hlog := Real.log_le_log hnormpos hnormub
    have hmul : Real.log (C₀ * Real.exp x) = Real.log C₀ + x := by
      rw [Real.log_mul (ne_of_gt hC₀) (ne_of_gt (Real.exp_pos x)), Real.log_exp]
    rw [hmul] at hlog
    simpa [add_comm] using hlog
  have hlognonneg : 0 ≤ Real.log ‖q‖ := Real.log_nonneg hnorm1
  have hlogabs : Real.log ‖q‖ ≤ x + |Real.log C₀| := by
    have := le_abs_self (Real.log C₀)
    linarith
  have hslope : slope * Real.log ‖q‖ ≤ L₀ * (x + |Real.log C₀|) := by
    have h1 : slope * Real.log ‖q‖ ≤ L₀ * Real.log ‖q‖ :=
      mul_le_mul_of_nonneg_right (le_abs_self slope) hlognonneg
    have h2 : L₀ * Real.log ‖q‖ ≤ L₀ * (x + |Real.log C₀|) :=
      mul_le_mul_of_nonneg_left hlogabs (abs_nonneg slope)
    dsimp [L₀] at h1 h2 ⊢
    exact h1.trans h2
  have hsector : slope * Real.log ‖q‖ < q.re := by
    dsimp [L₀, E₀] at hqlarge hslope
    have hbase : |slope| * (x + |Real.log C₀|) < q.re := by
      have := abs_nonneg threshold
      nlinarith
    exact hslope.trans_lt hbase
  change threshold < q.re ∧ slope * Real.log ‖q‖ < q.re
  exact ⟨hthreshold, hsector⟩

/-- A fixed multiple of a high enough exponential is able to dominate any
constant once the base grows: `exp L / (C (1 + L)^5)` eventually exceeds any
prescribed value. -/
private theorem exists_exp_div_pow_ge (C' B : ℝ) (hC' : 0 < C') (hC'1 : 1 ≤ C') :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ L : ℝ, T ≤ L → B ≤ Real.exp L / (C' * (1 + L) ^ 5) := by
  have hB : Tendsto (fun L : ℝ => Real.exp L / L ^ 6) atTop atTop :=
    Real.tendsto_exp_div_pow_atTop 6
  have hev : ∀ᶠ L : ℝ in atTop, 32 * C' * max B 0 ≤ Real.exp L / L ^ 6 :=
    tendsto_atTop.1 hB (32 * C' * max B 0)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 hev
  refine ⟨max 1 T₀, le_max_left _ _, ?_⟩
  intro L hL
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have h6 : 32 * C' * max B 0 ≤ Real.exp L / L ^ 6 :=
    hT₀ L ((le_max_right _ _).trans hL)
  have hE0 : 0 ≤ Real.exp L / L ^ 6 :=
    div_nonneg (Real.exp_pos L).le (by positivity)
  -- a fifth-power comparison: `L^6 / (C' (1 + L)^5) ≥ 1 / (32 C')`
  have hfac : 1 / (32 * C') ≤ L ^ 6 / (C' * (1 + L) ^ 5) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (1 + L) ^ 5 ≤ 32 * L ^ 5 := by
      have h2 : 1 + L ≤ 2 * L := by linarith
      have h3 : 0 ≤ 1 + L := by linarith
      calc (1 + L) ^ 5 ≤ (2 * L) ^ 5 := pow_le_pow_left₀ h3 h2 5
        _ = 32 * L ^ 5 := by ring
    have h2 : L ^ 5 ≤ L ^ 6 := by
      calc L ^ 5 = L ^ 5 * 1 := (mul_one _).symm
        _ ≤ L ^ 5 * L := mul_le_mul_of_nonneg_left hL1 (by positivity)
        _ = L ^ 6 := by ring
    nlinarith [h1, h2]
  have hstep : max B 0 ≤ (Real.exp L / L ^ 6) * (1 / (32 * C')) := by
    rw [← div_eq_mul_one_div]
    exact (le_div_iff₀ (by positivity)).mpr (by nlinarith [h6, mul_comm (32 * C') (max B 0)])
  have hprod : (Real.exp L / L ^ 6) * (1 / (32 * C')) ≤
      (Real.exp L / L ^ 6) * (L ^ 6 / (C' * (1 + L) ^ 5)) :=
    mul_le_mul_of_nonneg_left hfac hE0
  have hEq : (Real.exp L / L ^ 6) * (L ^ 6 / (C' * (1 + L) ^ 5)) =
      Real.exp L / (C' * (1 + L) ^ 5) := by
    field_simp
  calc B ≤ max B 0 := le_max_left _ _
    _ ≤ (Real.exp L / L ^ 6) * (1 / (32 * C')) := hstep
    _ ≤ (Real.exp L / L ^ 6) * (L ^ 6 / (C' * (1 + L) ^ 5)) := hprod
    _ = Real.exp L / (C' * (1 + L) ^ 5) := hEq

/-- Every own scale has positive real part on the domain of its band. -/
private theorem scale_own_re_pos {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (G.room sign j).domain) :
    0 < ((G.determination sign j).scale j z).re := by
  refine lt_of_lt_of_le ?_ (G.retained_buffer sign j j z le_rfl hz)
  have hL := G.reference_positive sign j j z.re hz.1
  exact div_pos (Real.exp_pos _) (pow_pos (by linarith) _)

/-- On one vertical slice of a band, the owning phase is Lipschitz with
constant `(1 + error) * rate`. -/
private theorem signedPhase_abs_sub_le {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) {sign : Bool} {j : Fin m} {u : ℝ}
    (hu : (G.room sign j).start < u) {a b : ℝ}
    (ha : a ∈ Ioo ((G.room sign j).lower u) ((G.room sign j).upper u))
    (hb : b ∈ Ioo ((G.room sign j).lower u) ((G.room sign j).upper u)) :
    |Hilbert16.Separation.signedPhase G sign j j u b -
        Hilbert16.Separation.signedPhase G sign j j u a| ≤
      (1 + G.error.value u) * P.rate j u * |b - a| := by
  by_cases hab : b = a
  · simp [hab]
  · let φ := Hilbert16.Separation.signedPhase G sign j j u
    let φ' : ℝ → ℝ := fun t =>
      fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).im)
        (atHeight sign u t) Complex.I
    let lo := min a b
    let hi := max a b
    have hminmax : lo < hi := by
      rcases lt_trichotomy a b with h | h | h
      · simpa [lo, hi, min_eq_left h.le, max_eq_right h.le] using h
      · exact absurd h.symm hab
      · simpa [lo, hi, min_eq_right h.le, max_eq_left h.le] using h
    have hlower : (G.room sign j).lower u < lo := by
      rw [lt_min_iff]
      exact ⟨ha.1, hb.1⟩
    have hupper : hi < (G.room sign j).upper u := by
      rw [max_lt_iff]
      exact ⟨ha.2, hb.2⟩
    have hseg (t : ℝ) (ht : t ∈ Icc lo hi) :
        t ∈ Ioo ((G.room sign j).lower u) ((G.room sign j).upper u) :=
      ⟨lt_of_lt_of_le hlower ht.1, lt_of_le_of_lt ht.2 hupper⟩
    have hdom (t : ℝ) (ht : t ∈ Ioo ((G.room sign j).lower u) ((G.room sign j).upper u)) :
        atHeight sign u t ∈ (G.room sign j).domain :=
      (Hilbert16.Separation.atHeight_mem_band_iff _ _ _).mpr ⟨hu, ht.1, ht.2⟩
    have hcont : ContinuousOn φ (Icc lo hi) := by
      intro t ht
      exact (Hilbert16.Separation.hasDerivAt_signedPhase G (hdom t (hseg t ht))).continuousAt
        |>.continuousWithinAt
    have hderiv : ∀ t ∈ Ioo lo hi, HasDerivAt φ (φ' t) t := by
      intro t ht
      exact Hilbert16.Separation.hasDerivAt_signedPhase G (hdom t (hseg t ⟨ht.1.le, ht.2.le⟩))
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hminmax hcont hderiv
    have hc_dom : atHeight sign u c ∈ (G.room sign j).domain :=
      hdom c (hseg c ⟨hc.1.le, hc.2.le⟩)
    have hspeed := G.angular_speed sign j j (atHeight sign u c) le_rfl hc_dom
    rw [Hilbert16.Separation.atHeight_re] at hspeed
    have hφ' : |φ' c| ≤ (1 + G.error.value u) * P.rate j u := by
      have habs : |φ' c - P.rate j u| ≤ G.error.value u * P.rate j u := by
        simpa [φ'] using hspeed
      have hrate_nonneg : 0 ≤ P.rate j u := (G.rates_positive sign j u hu).le
      calc |φ' c| = |(φ' c - P.rate j u) + P.rate j u| := by rw [sub_add_cancel]
        _ ≤ |φ' c - P.rate j u| + |P.rate j u| := abs_add_le _ _
        _ ≤ G.error.value u * P.rate j u + P.rate j u :=
            add_le_add habs (le_of_eq (abs_of_nonneg hrate_nonneg))
        _ = (1 + G.error.value u) * P.rate j u := by ring
    have hmul : φ' c * (hi - lo) = φ hi - φ lo := by
      rw [eq_div_iff (sub_ne_zero.mpr hminmax.ne')] at hslope
      exact hslope
    have hdiff : |φ hi - φ lo| ≤ (1 + G.error.value u) * P.rate j u * (hi - lo) := by
      rw [← hmul, abs_mul, abs_of_pos (sub_pos.mpr hminmax)]
      exact mul_le_mul_of_nonneg_right hφ' (sub_nonneg.mpr hminmax.le)
    have hspan : |b - a| = hi - lo := by
      rcases le_total a b with h | h
      · rw [show lo = a from min_eq_left h, show hi = b from max_eq_right h,
          abs_of_nonneg (sub_nonneg.mpr h)]
      · rw [show lo = b from min_eq_right h, show hi = a from max_eq_left h,
          abs_of_nonpos (sub_nonpos.mpr h)]
        ring
    have hphase : |φ b - φ a| = |φ hi - φ lo| := by
      rcases le_total a b with h | h
      · rw [show lo = a from min_eq_left h, show hi = b from max_eq_right h]
      · rw [show lo = b from min_eq_right h, show hi = a from max_eq_left h, abs_sub_comm]
    calc |φ b - φ a| = |φ hi - φ lo| := hphase
      _ ≤ (1 + G.error.value u) * P.rate j u * (hi - lo) := hdiff
      _ = (1 + G.error.value u) * P.rate j u * |b - a| := by rw [hspan]

/-- On the fringe of its own band, the cosine of the owning phase is at most a
fixed multiple of `epsilon / rate`, uniformly beyond a small-error threshold. -/
private theorem leadFringe_cos_bound {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) {sign : Bool} {i : Fin m} {z : ℂ} {C' : ℝ}
    (hz : z ∈ (G.room sign i).fringe)
    (herror : G.error.value z.re ≤ 1 / 10)
    (hC'1 : 1 ≤ C') (hconst : G.constant ≤ C') :
    Real.cos (((G.determination sign i).logarithm i z).im) ≤
      (1 + 2 * C') * (G.epsilon i / P.rate i z.re) := by
  let u := z.re
  let v := signedHeight sign z
  let ε := G.epsilon i
  let Λ := P.rate i u
  let good := (G.room sign i).good u
  have hstart : (G.room sign i).start < u := hz.1.1
  have hεpos : 0 < ε := G.epsilon_positive i
  have hΛpos : 0 < Λ := G.rates_positive sign i u hstart
  have herr0 : 0 ≤ G.error.value u := G.error.nonnegative u
  have herr1 : G.error.value u < 1 := by linarith
  have hcw : 0 < (G.room sign i).collarWidth u := (G.room sign i).collar_positive u hstart
  have hgoodpos : 0 < good := ((G.room sign i).collar_small u hstart).1
  have hvpos : 0 < v := by
    have h1 := hz.2.1
    have h2 : good - (G.room sign i).collarWidth u > 0 := by
      have := ((G.room sign i).collar_small u hstart).2
      linarith
    linarith
  have hv_upper : v < (G.room sign i).upper u := hz.1.2.2
  have hgood_mem : atHeight sign u good ∈ (G.room sign i).domain :=
    Hilbert16.Separation.good_height_mem_band (G.room sign i) hstart
  have hgood_bounds := (Hilbert16.Separation.atHeight_mem_band_iff (G.room sign i) u good).mp
    hgood_mem
  have hgood_lower : (G.room sign i).lower u < good := hgood_bounds.2.1
  have hgood_upper : good < (G.room sign i).upper u := hgood_bounds.2.2
  have hz_at : z = atHeight sign u v := (Hilbert16.Separation.atHeight_signedHeight sign z).symm
  have hmono := (Hilbert16.Separation.signedPhase_strictMonoOn G hstart (le_refl i) herr1).monotoneOn
  let φ : ℝ → ℝ := Hilbert16.Separation.signedPhase G sign i i u
  have hphase_good : 0 < φ good ∧ φ good < Real.pi / 2 := by
    have h := G.good_phase sign i u hstart
    simpa [φ, good, u, Hilbert16.Separation.signedPhase] using h
  have hcos_phase : ∀ t : ℝ, Real.cos (φ t) =
      Real.cos (((G.determination sign i).logarithm i (atHeight sign u t)).im) := by
    intro t
    cases sign <;> simp [φ, Hilbert16.Separation.signedPhase, lateralSign, Real.cos_neg]
  have hcos_good : Real.cos (φ good) = ε / Λ := by
    rw [hcos_phase]
    exact G.good_equation sign i u hstart
  by_cases hvg : good ≤ v
  · -- above the good contour: the phase stays in the first quadrant
    have hφ_le : φ good ≤ φ v :=
      hmono ⟨hgood_lower, hgood_upper⟩ ⟨hgood_lower.trans_le hvg, hv_upper⟩ hvg
    have hφ_le_pi2 : φ v ≤ Real.pi / 2 := by
      by_contra h
      push_neg at h
      have hcont : ContinuousOn φ (Icc good v) := by
        intro t ht
        have htmem : atHeight sign u t ∈ (G.room sign i).domain :=
          (Hilbert16.Separation.atHeight_mem_band_iff _ _ _).mpr
            ⟨hstart, hgood_lower.trans_le ht.1, ht.2.trans_lt hv_upper⟩
        exact (Hilbert16.Separation.hasDerivAt_signedPhase G htmem).continuousAt
          |>.continuousWithinAt
      have hpi : Real.pi / 2 ∈ Icc (φ good) (φ v) :=
        ⟨hphase_good.2.le, h.le⟩
      obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc hvg hcont hpi
      have htmem : atHeight sign u t ∈ (G.room sign i).domain :=
        (Hilbert16.Separation.atHeight_mem_band_iff _ _ _).mpr
          ⟨hstart, hgood_lower.trans_le ht.1, ht.2.trans_lt hv_upper⟩
      have hpos := scale_own_re_pos G htmem
      have hcos0 : Real.cos (((G.determination sign i).logarithm i (atHeight sign u t)).im) = 0 := by
        rw [← hcos_phase t, hφt, Real.cos_pi_div_two]
      rw [BandDetermination.scale, Complex.exp_re, hcos0, mul_zero] at hpos
      exact absurd hpos (lt_irrefl 0)
    have hcos_le : Real.cos (φ v) ≤ Real.cos (φ good) :=
      Real.cos_le_cos_of_nonneg_of_le_pi hphase_good.1.le
        (hφ_le_pi2.trans (by linarith [Real.pi_pos])) hφ_le
    calc Real.cos (((G.determination sign i).logarithm i z).im)
        = Real.cos (φ v) := by rw [hz_at, ← hcos_phase v]
      _ ≤ Real.cos (φ good) := hcos_le
      _ = ε / Λ := hcos_good
      _ ≤ (1 + 2 * C') * (ε / Λ) := by
          have hεΛ : 0 ≤ ε / Λ := div_nonneg hεpos.le hΛpos.le
          have hone : 1 ≤ 1 + 2 * C' := by linarith
          calc ε / Λ = 1 * (ε / Λ) := (one_mul _).symm
            _ ≤ (1 + 2 * C') * (ε / Λ) := mul_le_mul_of_nonneg_right hone hεΛ
  · -- in the thin part of the collar below the good contour
    push_neg at hvg
    have hvgood : v < good := hvg
    have hd_pos : 0 < good - v := by linarith
    have hd_cw : good - v < (G.room sign i).collarWidth u := by
      have := hz.2.1
      linarith
    have hord := (G.room sign i).ordered u hstart
    have hv_mem : v ∈ Ioo ((G.room sign i).lower u) ((G.room sign i).upper u) :=
      ⟨hord.1.trans hz.2.1, hv_upper⟩
    have hgood_mem' : good ∈ Ioo ((G.room sign i).lower u) ((G.room sign i).upper u) :=
      ⟨hgood_lower, hgood_upper⟩
    have hlip := signedPhase_abs_sub_le G hstart (a := v) (b := good) hv_mem hgood_mem'
    have hdiff : |φ v - φ good| ≤ (1 + G.error.value u) * Λ * (good - v) := by
      have := hlip
      rw [abs_sub_comm, abs_of_pos hd_pos] at this
      exact this
    have habs := Real.abs_cos_sub_cos_le (φ v) (φ good)
    have hcos_le : Real.cos (φ v) ≤ ε / Λ + (1 + G.error.value u) * Λ * (good - v) := by
      have h1 := (abs_le.mp habs).2
      rw [hcos_good] at h1
      linarith [h1, hdiff]
    have hcw_up := G.collar_width_upper sign i u hstart
    have hΛcw : Λ * (G.room sign i).collarWidth u ≤ G.constant * ε / Λ := by
      have h2 : Λ * (G.room sign i).collarWidth u ≤ Λ * (G.constant * ε / Λ ^ 2) :=
        mul_le_mul_of_nonneg_left hcw_up hΛpos.le
      have h3 : Λ * (G.constant * ε / Λ ^ 2) = G.constant * ε / Λ := by
        field_simp
      rw [← h3]
      exact h2
    have hterm : (1 + G.error.value u) * Λ * (good - v) ≤ 2 * C' * (ε / Λ) := by
      have h1 : Λ * (good - v) ≤ Λ * (G.room sign i).collarWidth u :=
        mul_le_mul_of_nonneg_left hd_cw.le hΛpos.le
      have hεΛ0 : 0 ≤ ε / Λ := div_nonneg hεpos.le hΛpos.le
      have h1e : 1 + G.error.value u ≤ 2 := by linarith
      have hgc : (1 + G.error.value u) * G.constant ≤ 2 * C' := by
        have hcoef : 0 ≤ G.constant := G.constant_positive.le
        nlinarith [hconst, h1e]
      calc (1 + G.error.value u) * Λ * (good - v)
          = (1 + G.error.value u) * (Λ * (good - v)) := by ring
        _ ≤ (1 + G.error.value u) * (Λ * (G.room sign i).collarWidth u) :=
            mul_le_mul_of_nonneg_left h1 (by linarith)
        _ ≤ (1 + G.error.value u) * (G.constant * ε / Λ) :=
            mul_le_mul_of_nonneg_left hΛcw (by linarith)
        _ = ((1 + G.error.value u) * G.constant) * (ε / Λ) := by ring
        _ ≤ (2 * C') * (ε / Λ) := mul_le_mul_of_nonneg_right hgc hεΛ0
    have hfinal : Real.cos (φ v) ≤ (1 + 2 * C') * (ε / Λ) := by
      calc Real.cos (φ v) ≤ ε / Λ + 2 * C' * (ε / Λ) :=
            hcos_le.trans (by linarith [hterm])
        _ = (1 + 2 * C') * (ε / Λ) := by ring
    calc Real.cos (((G.determination sign i).logarithm i z).im)
        = Real.cos (φ v) := by rw [hz_at, ← hcos_phase v]
      _ ≤ (1 + 2 * C') * (ε / Λ) := hfinal


/-- The stable plan side weight of a request, multiplied by the transition budget
factor, is at most the plan's budget side weight. -/
private theorem stableBudgetSideWeight_ge_plan {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {S : StableSpec} {C : StableCertificate K S} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.stable S C) D) (W : PacketRequest m n k b) :
    (2 + 2 * maxTransitionBudget W) * stablePlanSideWeight A ≤ stableBudgetSideWeight A W := by
  unfold stableBudgetSideWeight
  set X : ℝ := stablePlanSideWeight A + stablePresentationSideWeight A +
    ∑ t : Fin (m + 3), ∑ l, |stableExponent A t l| with hX
  have hX0 : 0 ≤ X := by
    have h1 := stablePlanSideWeight_nonneg A
    have h2 := stablePresentationSideWeight_nonneg A
    have h3 : 0 ≤ ∑ t : Fin (m + 3), ∑ l, |stableExponent A t l| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [hX]; linarith
  have hplan : stablePlanSideWeight A ≤ X := by
    have h2 := stablePresentationSideWeight_nonneg A
    have h3 : 0 ≤ ∑ t : Fin (m + 3), ∑ l, |stableExponent A t l| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [hX]; linarith
  have hD : (1 : ℝ) ≤ 1 + (maxDerivativeLength W : ℝ) := by
    have h : (0 : ℝ) ≤ (maxDerivativeLength W : ℝ) := by positivity
    linarith
  have hP : (1 : ℝ) ≤ 1 + maxPrefixMass W := by linarith [maxPrefixMass_nonneg W]
  have hM3 : (1 : ℝ) ≤ (m : ℝ) + 3 := by
    have h : (0 : ℝ) ≤ (m : ℝ) := by positivity
    linarith
  have hDP : (1 : ℝ) ≤ (1 + (maxDerivativeLength W : ℝ)) * (1 + maxPrefixMass W) := by
    nlinarith [hD, hP]
  have hF : (1 : ℝ) ≤ (1 + (maxDerivativeLength W : ℝ)) * (1 + maxPrefixMass W) *
      ((m : ℝ) + 3) := by
    nlinarith [hDP, hM3]
  have hB0' : 0 ≤ 2 + 2 * maxTransitionBudget W := by
    have h := maxTransitionBudget_nonneg W
    linarith
  calc (2 + 2 * maxTransitionBudget W) * stablePlanSideWeight A
      ≤ (2 + 2 * maxTransitionBudget W) * X := mul_le_mul_of_nonneg_left hplan hB0'
    _ = (2 + 2 * maxTransitionBudget W) * 1 * X := by ring
    _ ≤ (2 + 2 * maxTransitionBudget W) * ((1 + (maxDerivativeLength W : ℝ)) *
          (1 + maxPrefixMass W) * ((m : ℝ) + 3)) * X := by
        have h1 : (2 + 2 * maxTransitionBudget W) * 1 ≤
            (2 + 2 * maxTransitionBudget W) * ((1 + (maxDerivativeLength W : ℝ)) *
              (1 + maxPrefixMass W) * ((m : ℝ) + 3)) :=
          mul_le_mul_of_nonneg_left hF hB0'
        exact mul_le_mul_of_nonneg_right h1 hX0
    _ = (2 + 2 * maxTransitionBudget W) * (1 + (maxDerivativeLength W : ℝ)) *
          (1 + maxPrefixMass W) * ((m : ℝ) + 3) * X := by ring

/-- On the fringe of the leading band of every test of a controlled family of a stable plan, beyond one threshold
of the family, the complex clock at the test input lies in any given clock sector, its real part dominates
`A₀ (1 - 1/(4(1+B))) Re Z_i` up to a constant, and its modulus dominates any fixed multiple of `Re Z_i`.
Source: `07-regular.tex:449–457`; `02-flags.tex:581–634`; `04-calculus.tex:141–158`. -/
theorem stable_leadFringe_clock (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (hT : T.Covers (stableRequestPlan X C hC A word R').comparisons)
    (seed : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i))
    (threshold slope M : ℝ) :
    ∃ (K₀ : ℝ) (H₀ : RateThreshold m),
      (∀ e ∈ H₀.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ r sign z, z ∈ ((T.test r).geometry.room sign (stableLeadNode A)).fringe →
        H₀.Ready (T.test r).path z.re →
        flagComplexClock (stableChartExtension A) (A.clockExpression 0) (stableChartData A).clock
            ((T.test r).input z) ∈ clockSector threshold slope ∧
          stableLeadCoeff A * (1 - 1 / (4 * (1 + maxTransitionBudget
              (buildInitialSourcePlan (stableCore X C hC A word) R').toPlannedPacketRequest.working))) *
              (((T.test r).geometry.determination sign (stableLeadNode A)).scale (stableLeadNode A) z).re - K₀ ≤
            (flagComplexClock (stableChartExtension A) (A.clockExpression 0) (stableChartData A).clock
              ((T.test r).input z)).re ∧
          M * (((T.test r).geometry.determination sign (stableLeadNode A)).scale (stableLeadNode A) z).re ≤
            ‖flagComplexClock (stableChartExtension A) (A.clockExpression 0) (stableChartData A).clock
              ((T.test r).input z)‖ ∧
          M ≤ (((T.test r).geometry.determination sign (stableLeadNode A)).scale (stableLeadNode A) z).re := by
  classical
  -- constants fixed by the plan
  set c : Space m := (stablePrimary A).coefficient with hc_def
  set i : Fin m := stableLeadNode A with hi_def
  have hA0 : 0 < stableLeadCoeff A := stableLeadCoeff_pos A
  have hciA : c i = stableLeadCoeff A := rfl
  have hlow : ∀ l, l < i → c l = 0 := (stablePrimary A).positive_leading.choose_spec.2
  have hm : 0 < m := stableMap_nodes_pos A
  let last : Fin m := ⟨m - 1, by omega⟩
  let S : ℝ := ∑ l, |stableRatioCoeff A l|
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let Ctot : ℝ := ∑ l, |c l|
  have hCtot0 : 0 ≤ Ctot := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let C' : ℝ := max 1 T.commonBound
  have hC'1 : 1 ≤ C' := le_max_left 1 T.commonBound
  have hC'pos : 0 < C' := lt_of_lt_of_le zero_lt_one hC'1
  set W₀ : PacketRequest m n k b :=
    (buildInitialSourcePlan (stableCore X C hC A word) R').toPlannedPacketRequest.working with hW₀
  let B : ℝ := maxTransitionBudget W₀
  have hB0 : 0 ≤ B := maxTransitionBudget_nonneg W₀
  have hδ1 : 1 / (4 * (1 + B)) < 1 := by
    have h1 : (1 : ℝ) ≤ 1 + B := by linarith
    have h4 : (4 : ℝ) ≤ 4 * (1 + B) := by nlinarith
    rw [div_lt_one (by positivity)]
    nlinarith
  -- the clock remainder is bounded on the working room
  have hball : Metric.ball (complexify b) (2 * stableChartRadius A) ⊆
      (stableBaseChartData A).ordinaryDomain :=
    (Metric.ball_subset_ball (by linarith only [stableChartRadius_pos A])).trans (ball_stableChartRadius A)
  obtain ⟨K₀, hK₀⟩ := StableChartData.exists_restrict_clock_bound (stableBaseChartData A)
    (stableChartRadius_pos A) hball
  let Kr : ℝ := max K₀ 0
  have hKr0 : 0 ≤ Kr := le_max_right _ _
  have hKr : K₀ ≤ Kr := le_max_left _ _
  obtain ⟨Tsec, hTsec0, hTsec⟩ := stable_clockSector_of_bounds_five
    (stableLeadCoeff A * (1 - 1 / (4 * (1 + B))) / C') (2 * stableLeadCoeff A * Real.exp 1) Kr
    threshold slope (by
      have h1 : 0 < 1 - 1 / (4 * (1 + B)) := by linarith
      positivity) (by positivity) hKr0
  obtain ⟨Tgrow, hTgrow1, hTgrow⟩ := exists_exp_div_pow_ge C'
    (max (max M 0) (4 * Kr / stableLeadCoeff A)) hC'pos hC'1
  let Emax : ℝ := (stableRequestPlan X C hC A word R').working.maximumJoinEpsilon i
  have hEmax0 : 0 < Emax := (stableRequestPlan X C hC A word R').working.maximumJoinEpsilon_positive i
  let Rspd : ℝ := max 0 (2 * (1 + 2 * C') * Emax * max M 0 / stableLeadCoeff A)
  let D : ℝ := max 1 (16 * (Ctot + 1) / stableLeadCoeff A) + 1
  have hDpos : 0 < D := by
    have h1 : (0 : ℝ) < max 1 (16 * (Ctot + 1) / stableLeadCoeff A) :=
      lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    linarith
  have hD1 : 1 ≤ D := by
    have h1 : (1 : ℝ) ≤ max 1 (16 * (Ctot + 1) / stableLeadCoeff A) := le_max_left _ _
    linarith
  have hDlog : 0 ≤ Real.log D := Real.log_nonneg hD1
  let gL : ℝ := Real.log D + 1 / 5
  have hgL0 : 0 ≤ gL := by
    rw [show gL = Real.log D + 1 / 5 from rfl]
    linarith
  obtain ⟨uE, huE⟩ : ∃ uE, ∀ u ≥ uE, T.geometry_error.value u ≤ 1 / 10 :=
    Filter.mem_atTop_sets.mp (T.geometry_error.tends_zero (Iic_mem_nhds (by norm_num)))
  let L₀ : List (RateExpression m × ℝ) :=
    (.logarithm i, max Tsec Tgrow) :: (.logarithm last, Real.exp uE) ::
      (.speed i, Rspd) :: allGapComparisons m gL
  refine ⟨Kr, ⟨L₀⟩, ?_, ?_⟩
  · intro e he
    dsimp only [L₀] at he
    simp only [List.mem_cons] at he
    rcases he with rfl | rfl | rfl | hegap
    · obtain ⟨t, ht, hte⟩ := T.logarithm_comparisons i
      exact ⟨t, ht, hte.symm⟩
    · obtain ⟨t, ht, hte⟩ := T.logarithm_comparisons last
      exact ⟨t, ht, hte.symm⟩
    · obtain ⟨t, ht, hte⟩ := T.speed_comparisons i
      exact ⟨t, ht, hte.symm⟩
    · obtain ⟨a', b', hab', rfl⟩ := stable_mem_allGapComparisons.mp hegap
      obtain ⟨t, ht, hte⟩ := T.gap_comparisons a' b' hab'
      exact ⟨t, ht, hte.symm⟩
  · intro r sign z hz hReady
    set G : AngularGeometry (T.test r).path := (T.test r).geometry with hG
    set u : ℝ := z.re with hu
    set v : ℝ := signedHeight sign z with hv
    set L : ℝ := (T.test r).path.referenceLog i u with hL
    set Ze : Fin m → ℂ := fun l => (G.determination sign i).scale l z with hZe
    set o : ℂ := (stableChartData A).clock.value ((T.test r).ordinary.value z) with ho
    set q : ℂ := flagComplexClock (stableChartExtension A) (A.clockExpression 0)
      (stableChartData A).clock ((T.test r).input z) with hq
    have hstart : (G.room sign i).start < u := hz.1.1
    have hside : signedHeight sign z ≤ (G.room sign i).side z.re := hz.2.2
    have hu_start : (T.test r).path.start < u := by
      have h1 := hstart
      rw [G.common_start] at h1
      exact lt_of_le_of_lt G.path_start h1
    have hlast : (T.test r).path.smallestNode = last := by
      apply Fin.ext
      have h1 := (T.test r).path.smallest_last
      simp only [last]
      omega
    have hmem1 : ((.logarithm i, max Tsec Tgrow) : RateExpression m × ℝ) ∈ L₀ := by
      dsimp only [L₀]
      exact List.mem_cons_self
    have hmem2 : ((.logarithm last, Real.exp uE) : RateExpression m × ℝ) ∈ L₀ := by
      dsimp only [L₀]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    have hmem3 : ((.speed i, Rspd) : RateExpression m × ℝ) ∈ L₀ := by
      dsimp only [L₀]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have huE_le : uE ≤ u := by
      have h1 := hReady (.logarithm last, Real.exp uE) hmem2
      change Real.exp uE ≤ (T.test r).path.referenceLog last u at h1
      rw [← hlast, (T.test r).path.smallest_log u hu_start, Real.exp_le_exp] at h1
      exact h1
    have herr : G.error.value u ≤ 1 / 10 := (T.geometry_error_bound r u ((T.test r).cut_le_re_of_mem_room hz.1)).trans
      (huE u huE_le)
    have hLsec : Tsec ≤ L := by
      have h1 := hReady (.logarithm i, max Tsec Tgrow) hmem1
      change max Tsec Tgrow ≤ (T.test r).path.referenceLog i u at h1
      exact (le_max_left _ _).trans h1
    have hLgrow : Tgrow ≤ L := by
      have h1 := hReady (.logarithm i, max Tsec Tgrow) hmem1
      change max Tsec Tgrow ≤ (T.test r).path.referenceLog i u at h1
      exact (le_max_right _ _).trans h1
    have hRspd : Rspd ≤ (T.test r).path.rate i u := by
      have h1 := hReady (.speed i, Rspd) hmem3
      change Rspd ≤ (T.test r).path.rate i u at h1
      exact h1
    have hgaps : ∀ l, i < l →
        gL ≤ (T.test r).path.referenceLog i u - (T.test r).path.referenceLog l u := by
      intro l hil
      have hmemg : (gapExpression i l, gL) ∈ L₀ := by
        dsimp only [L₀]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (stable_mem_allGapComparisons.mpr ⟨i, l, hil, rfl⟩)))
      have h1 := hReady (gapExpression i l, gL) hmemg
      change gL ≤ (T.test r).path.referenceLog i u + -1 * (T.test r).path.referenceLog l u at h1
      linarith
    have hL1 : 1 ≤ L := by
      have h1 := G.reference_positive sign i i u hstart
      exact le_of_lt h1
    have hεpos : 0 < G.epsilon i := G.epsilon_positive i
    have hΛpos : 0 < (T.test r).path.rate i u := G.rates_positive sign i u hstart
    have hwpos : 0 < G.sideWeight := G.sideWeight_positive
    have hZpos : ∀ l, i ≤ l → 0 < (Ze l).re := by
      intro l hil
      refine lt_of_lt_of_le ?_ (G.retained_buffer sign i l z hil hz.1)
      have hLl := G.reference_positive sign i l u hstart
      exact div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
    have hZi_pos : 0 < (Ze i).re := hZpos i le_rfl
    -- the clock is the primary sum plus the ordinary remainder
    have hbg : ∀ l, (G.determination sign i).background z l =
        (stableChartExtension A).background ((T.test r).ordinary.value z) l := by
      have h1 := stable_chartBackground_of_evaluation (stableJet X C hC A word) hm (seed r) sign i z hz.1
      exact h1
    have hclock_primary : A.clockExpression 0 = .primary (stable_clock_primary A).choose :=
      (stable_clock_primary A).choose_spec
    have hq_eq : q = (∑ l, (c l : ℂ) * Ze l) + o := by
      rw [hq, ho]
      unfold flagComplexClock
      rw [complexOrdinaryPart_packetInput (T.test r) z]
      congr 1
      apply Finset.sum_congr rfl
      intro l _
      rw [stable_flagScales_input_eq_scale (stableChartExtension A) (T.test r) hz.1 hbg l]
      congr 1
      rw [hclock_primary]
      rfl
    have hsecond : ∑ l ∈ Finset.univ.filter (fun l => ¬ i < l), (c l : ℂ) * Ze l =
        (c i : ℂ) * Ze i := by
      refine Finset.sum_eq_single i ?_ ?_
      · intro bb hb hbi
        have hbnot : ¬ i < bb := (Finset.mem_filter.mp hb).2
        have hbb : bb < i := lt_of_le_of_ne (le_of_not_gt hbnot) hbi
        rw [hlow bb hbb]
        simp
      · intro hmem
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, (lt_irrefl i : ¬ i < i)⟩) hmem
    have hsplit : (∑ l, (c l : ℂ) * Ze l) =
        (c i : ℂ) * Ze i + ∑ l ∈ Finset.univ.filter (fun l => i < l), (c l : ℂ) * Ze l := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin m)))
        (p := fun l => i < l), hsecond]
      exact add_comm _ _
    have hsum_re_full : (∑ l, (c l : ℂ) * Ze l).re = ∑ l, c l * (Ze l).re := by
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun l _ => by simp [Complex.mul_re]
    have hsum_re_filt : (∑ l ∈ Finset.univ.filter (fun l => i < l), (c l : ℂ) * Ze l).re =
        ∑ l ∈ Finset.univ.filter (fun l => i < l), c l * (Ze l).re := by
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun l _ => by simp [Complex.mul_re]
    have hq_re : q.re = stableLeadCoeff A * (Ze i).re +
        (∑ l ∈ Finset.univ.filter (fun l => i < l), c l * (Ze l).re) + o.re := by
      rw [hq_eq, hsplit, Complex.add_re, Complex.add_re, hsum_re_filt]
      have : ((c i : ℂ) * Ze i).re = stableLeadCoeff A * (Ze i).re := by
        rw [Complex.mul_re, ← hciA]
        simp
      rw [this]
    -- the side buffer controls the later real parts
    have hsumZ_le : (∑ l ∈ Finset.univ.filter (fun l => i < l), (Ze l).re) ≤
        (Ze i).re / G.sideWeight := by
      have hsb := G.side_buffer sign i z hz
      have hmu0 : 0 ≤ (T.test r).path.scale i u /
          (G.constant * Real.rpow ((T.test r).path.referenceLog i u) (G.sidePower + 1)) := by
        refine div_nonneg (Real.exp_pos _).le ?_
        exact mul_nonneg G.constant_positive.le (Real.rpow_nonneg (by linarith) _)
      have h1 : G.sideWeight * (∑ l ∈ Finset.univ.filter (fun l => i < l), (Ze l).re) ≤
          (Ze i).re := by linarith only [hsb, hmu0]
      calc (∑ l ∈ Finset.univ.filter (fun l => i < l), (Ze l).re)
          = G.sideWeight * (∑ l ∈ Finset.univ.filter (fun l => i < l), (Ze l).re) /
              G.sideWeight := by field_simp
        _ ≤ (Ze i).re / G.sideWeight := div_le_div_of_nonneg_right h1 hwpos.le
    -- the plan side weight dominates the budget weight
    have hbudget : (2 + 2 * B) * stablePlanSideWeight A ≤ G.sideWeight := by
      have h1 : stableBudgetSideWeight A W₀ ≤
          (stableRequestPlan X C hC A word R').working.minimumSideWeight := by
        rw [hW₀]
        exact stableRequestPlan_budgetSideWeight X C hC A word R'
      have h2 : (2 + 2 * B) * stablePlanSideWeight A ≤ stableBudgetSideWeight A W₀ := by
        rw [hW₀]
        exact stableBudgetSideWeight_ge_plan A _
      exact h2.trans (h1.trans (T.test r).side_weight_guard)
    have hwB : 4 * (1 + B) * (1 + 2 * S) ≤ G.sideWeight := by
      have h := hbudget
      have hpl : stablePlanSideWeight A = 2 + 4 * S := rfl
      rw [hpl] at h
      nlinarith only [h, hB0, hS0]
    have hSw : S / G.sideWeight ≤ 1 / (8 * (1 + B)) := by
      have hden : 0 < 4 * (1 + B) * (1 + 2 * S) := by positivity
      have hden2 : 0 < 8 * (1 + B) := by positivity
      have h1 : S / G.sideWeight ≤ S / (4 * (1 + B) * (1 + 2 * S)) :=
        div_le_div_of_nonneg_left hS0 hden hwB
      have h2 : S / (4 * (1 + B) * (1 + 2 * S)) ≤ 1 / (8 * (1 + B)) := by
        rw [div_le_div_iff₀ hden hden2]
        nlinarith only [hB0, hS0]
      exact h1.trans h2
    have hcoef_sum : -(stableLeadCoeff A * S * (Ze i).re / G.sideWeight) ≤
        ∑ l ∈ Finset.univ.filter (fun l => i < l), c l * (Ze l).re := by
      have hpt : ∀ l ∈ Finset.univ.filter (fun l => i < l),
          -(stableLeadCoeff A * S) * (Ze l).re ≤ c l * (Ze l).re := by
        intro l hl
        have hil : i < l := (Finset.mem_filter.mp hl).2
        have hne : l ≠ i := ne_of_gt hil
        have hne' : l ≠ stableLeadNode A := by simpa only [hi_def] using hne
        have hratio : stableRatioCoeff A l = c l / stableLeadCoeff A := by
          simp only [stableRatioCoeff, hne', if_false]
          rfl
        have hle : |stableRatioCoeff A l| ≤ S :=
          Finset.single_le_sum (f := fun l => |stableRatioCoeff A l|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
        have hcle : |c l| ≤ stableLeadCoeff A * S := by
          calc |c l| = stableLeadCoeff A * |c l / stableLeadCoeff A| := by
                rw [abs_div, abs_of_pos hA0]
                field_simp
              _ = stableLeadCoeff A * |stableRatioCoeff A l| := by rw [hratio]
              _ ≤ stableLeadCoeff A * S := mul_le_mul_of_nonneg_left hle hA0.le
        have h1 : -(stableLeadCoeff A * S) ≤ c l := by
          have h2 := neg_abs_le (c l)
          linarith
        exact mul_le_mul_of_nonneg_right h1 (hZpos l hil.le).le
      have hsum' : (stableLeadCoeff A * S) * (∑ l ∈ Finset.univ.filter (fun l => i < l), (Ze l).re) ≤
          (stableLeadCoeff A * S) * ((Ze i).re / G.sideWeight) :=
        mul_le_mul_of_nonneg_left hsumZ_le (mul_nonneg hA0.le hS0)
      calc -(stableLeadCoeff A * S * (Ze i).re / G.sideWeight)
          = -(stableLeadCoeff A * S) * ((Ze i).re / G.sideWeight) := by ring
        _ ≤ -(stableLeadCoeff A * S) * (∑ l ∈ Finset.univ.filter (fun l => i < l), (Ze l).re) := by
            linarith only [hsum']
        _ = ∑ l ∈ Finset.univ.filter (fun l => i < l), -(stableLeadCoeff A * S) * (Ze l).re := by
            rw [Finset.mul_sum]
        _ ≤ ∑ l ∈ Finset.univ.filter (fun l => i < l), c l * (Ze l).re :=
            Finset.sum_le_sum hpt
    have ho_norm : ‖o‖ ≤ Kr := by
      have h1 : ‖o‖ ≤ K₀ := by
        rw [ho]
        exact hK₀ _ (fitPlanRoom_inside _ _ (isOpen_stablePlanRoom X C hC A word _)
          (germ_mem_stablePlanRoom X C hC A word _)
          (((T.test r).room_ordinary_range hz.1).2)).1.1
      linarith
    have hreal : stableLeadCoeff A * (1 - 1 / (4 * (1 + B))) * (Ze i).re - Kr ≤ q.re := by
      have h1 : stableLeadCoeff A * S * (Ze i).re / G.sideWeight ≤
          1 / (4 * (1 + B)) * (stableLeadCoeff A * (Ze i).re) := by
        have h2 : stableLeadCoeff A * (S / G.sideWeight) ≤
            stableLeadCoeff A * (1 / (8 * (1 + B))) := mul_le_mul_of_nonneg_left hSw hA0.le
        have h3 : stableLeadCoeff A * (S / G.sideWeight) * (Ze i).re ≤
            stableLeadCoeff A * (1 / (8 * (1 + B))) * (Ze i).re :=
          mul_le_mul_of_nonneg_right h2 hZi_pos.le
        have h4 : 1 / (8 * (1 + B)) ≤ 1 / (4 * (1 + B)) :=
          one_div_le_one_div_of_le (by positivity) (by nlinarith)
        have h5 : stableLeadCoeff A * (1 / (8 * (1 + B))) * (Ze i).re ≤
            stableLeadCoeff A * (1 / (4 * (1 + B))) * (Ze i).re := by
          have h6 := mul_le_mul_of_nonneg_right h4 hZi_pos.le
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h6 hA0.le
        calc stableLeadCoeff A * S * (Ze i).re / G.sideWeight
            = stableLeadCoeff A * (S / G.sideWeight) * (Ze i).re := by ring
          _ ≤ stableLeadCoeff A * (1 / (8 * (1 + B))) * (Ze i).re := h3
          _ ≤ stableLeadCoeff A * (1 / (4 * (1 + B))) * (Ze i).re := h5
          _ = 1 / (4 * (1 + B)) * (stableLeadCoeff A * (Ze i).re) := by ring
      have h2 : -Kr ≤ o.re := by
        have h1 : |o.re| ≤ Kr := (Complex.abs_re_le_norm o).trans ho_norm
        exact (abs_le.mp h1).1
      rw [hq_re]
      nlinarith only [hcoef_sum, h2, h1, hZi_pos]
    -- the modulus is not smaller than the leading scale
    have hZi_norm : ‖Ze i‖ = Real.exp (((G.determination sign i).logarithm i z).re) := by
      simp only [hZe, BandDetermination.scale, Complex.norm_exp]
    have hZl_norm : ∀ l, ‖Ze l‖ =
        Real.exp (((G.determination sign i).logarithm l z).re) := by
      intro l
      simp only [hZe, BandDetermination.scale, Complex.norm_exp]
    have hratio_l : ∀ l, i < l → ‖Ze l‖ ≤ ‖Ze i‖ / D := by
      intro l hil
      have hLl := G.angular_real sign i l z hil.le hz.1
      have hLi := G.angular_real sign i i z le_rfl hz.1
      have hgl := hgaps l hil
      have hdiff : ((G.determination sign i).logarithm l z).re -
          ((G.determination sign i).logarithm i z).re ≤ -gL + 2 * G.error.value u := by
        have h1 : ((G.determination sign i).logarithm l z).re ≤
            (T.test r).path.referenceLog l u + G.error.value u := by
          linarith only [(abs_le.mp hLl).2]
        have h2 : (T.test r).path.referenceLog i u - G.error.value u ≤
            ((G.determination sign i).logarithm i z).re := by
          linarith only [(abs_le.mp hLi).1]
        linarith
      have hsmall : Real.exp (-gL + 2 * G.error.value u) ≤ 1 / D := by
        have h2e : 2 * G.error.value u ≤ 1 / 5 := by linarith
        have hlogD : Real.exp (Real.log D) = D := Real.exp_log hDpos
        have hgL : gL = Real.log D + 1 / 5 := rfl
        calc Real.exp (-gL + 2 * G.error.value u) ≤ Real.exp (-Real.log D) := by
              apply Real.exp_le_exp.mpr
              linarith
          _ = 1 / D := by rw [Real.exp_neg, hlogD, one_div]
      have hfac : Real.exp (((G.determination sign i).logarithm l z).re) =
          Real.exp (((G.determination sign i).logarithm i z).re) *
            Real.exp (((G.determination sign i).logarithm l z).re -
              ((G.determination sign i).logarithm i z).re) := by
        rw [← Real.exp_add]
        ring_nf
      calc ‖Ze l‖ = Real.exp (((G.determination sign i).logarithm l z).re) := hZl_norm l
        _ = Real.exp (((G.determination sign i).logarithm i z).re) *
            Real.exp (((G.determination sign i).logarithm l z).re -
              ((G.determination sign i).logarithm i z).re) := hfac
        _ ≤ Real.exp (((G.determination sign i).logarithm i z).re) * (1 / D) :=
            mul_le_mul_of_nonneg_left
              ((Real.exp_le_exp.mpr hdiff).trans hsmall) (Real.exp_pos _).le
        _ = ‖Ze i‖ / D := by rw [hZi_norm]; ring
    have hSsum_norm : ‖∑ l ∈ Finset.univ.filter (fun l => i < l), (c l : ℂ) * Ze l‖ ≤
        stableLeadCoeff A / 4 * ‖Ze i‖ := by
      have h1 : ‖∑ l ∈ Finset.univ.filter (fun l => i < l), (c l : ℂ) * Ze l‖ ≤
          ∑ l ∈ Finset.univ.filter (fun l => i < l), ‖(c l : ℂ) * Ze l‖ := norm_sum_le _ _
      have h2 : ∑ l ∈ Finset.univ.filter (fun l => i < l), ‖(c l : ℂ) * Ze l‖ ≤
          ∑ l ∈ Finset.univ.filter (fun l => i < l), |c l| * (‖Ze i‖ / D) := by
        apply Finset.sum_le_sum
        intro l hl
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hratio_l l (Finset.mem_filter.mp hl).2) (abs_nonneg _)
      have h3 : ∑ l ∈ Finset.univ.filter (fun l => i < l), |c l| * (‖Ze i‖ / D) =
          (∑ l ∈ Finset.univ.filter (fun l => i < l), |c l|) * (‖Ze i‖ / D) :=
        (Finset.sum_mul _ _ _).symm
      have h4 : (∑ l ∈ Finset.univ.filter (fun l => i < l), |c l|) ≤ Ctot := by
        have hsum : (∑ l ∈ Finset.univ.filter (fun l => i < l), |c l|) ≤ ∑ l, |c l| := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro x hx
            simp
          · intro x _ _
            exact abs_nonneg (c x)
        exact hsum
      have hD16 : 16 * (Ctot + 1) / stableLeadCoeff A ≤ D := by
        have h1 : 16 * (Ctot + 1) / stableLeadCoeff A ≤
            max 1 (16 * (Ctot + 1) / stableLeadCoeff A) := le_max_right _ _
        linarith
      have hA0D : 16 * (Ctot + 1) ≤ stableLeadCoeff A * D := by
        have h2 := mul_le_mul_of_nonneg_left hD16 hA0.le
        have h3 : stableLeadCoeff A * (16 * (Ctot + 1) / stableLeadCoeff A) = 16 * (Ctot + 1) :=
          mul_div_cancel₀ _ hA0.ne'
        rwa [h3] at h2
      have hCtotD : Ctot / D ≤ stableLeadCoeff A / 16 := by
        rw [div_le_div_iff₀ hDpos (by norm_num : (0 : ℝ) < 16)]
        nlinarith only [hA0D, hCtot0]
      calc ‖∑ l ∈ Finset.univ.filter (fun l => i < l), (c l : ℂ) * Ze l‖
          ≤ ∑ l ∈ Finset.univ.filter (fun l => i < l), ‖(c l : ℂ) * Ze l‖ := h1
        _ ≤ ∑ l ∈ Finset.univ.filter (fun l => i < l), |c l| * (‖Ze i‖ / D) := h2
        _ = (∑ l ∈ Finset.univ.filter (fun l => i < l), |c l|) * (‖Ze i‖ / D) := h3
        _ ≤ Ctot * (‖Ze i‖ / D) :=
            mul_le_mul_of_nonneg_right h4 (div_nonneg (norm_nonneg _) hDpos.le)
        _ = (Ctot / D) * ‖Ze i‖ := by ring
        _ ≤ (stableLeadCoeff A / 16) * ‖Ze i‖ :=
            mul_le_mul_of_nonneg_right hCtotD (norm_nonneg _)
        _ ≤ stableLeadCoeff A / 4 * ‖Ze i‖ := by
            apply mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have hG : Real.exp L / (C' * (1 + L) ^ 5) ≤ (Ze i).re := by
      have hinward := G.inward_buffer sign i z hz.1 hz.2.2
      have hsum_nn : 0 ≤ ∑ l ∈ Finset.univ.filter (fun l => i < l), (Ze l).re :=
        Finset.sum_nonneg fun l hl => (hZpos l (Finset.mem_filter.mp hl).2.le).le
      have hwSum : 0 ≤ G.sideWeight * (∑ l ∈ Finset.univ.filter (fun l => i < l), (Ze l).re) :=
        mul_nonneg G.sideWeight_positive.le hsum_nn
      have hmu : (T.test r).path.scale i u /
          (G.constant * Real.rpow ((T.test r).path.referenceLog i u) (G.sidePower + 1)) ≤
            (Ze i).re := by linarith only [hinward, hwSum]
      have hscale : (T.test r).path.scale i u = Real.exp L := rfl
      rw [hscale] at hmu
      have hrpow : Real.rpow L (G.sidePower + 1) ≤ (1 + L) ^ 5 := by
        have hsp : G.sidePower + 1 ≤ 5 := by linarith only [G.sidePower_upper]
        calc Real.rpow L (G.sidePower + 1) ≤ Real.rpow L 5 :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) hsp
          _ = L ^ 5 := Real.rpow_natCast L 5
          _ ≤ (1 + L) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
      have hden_le : G.constant * Real.rpow L (G.sidePower + 1) ≤ C' * (1 + L) ^ 5 := by
        have hc : G.constant ≤ C' := (T.geometry_bound r).trans (le_max_right 1 T.commonBound)
        calc G.constant * Real.rpow L (G.sidePower + 1)
            ≤ C' * Real.rpow L (G.sidePower + 1) :=
              mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (by linarith) _)
          _ ≤ C' * (1 + L) ^ 5 := mul_le_mul_of_nonneg_left hrpow hC'pos.le
      have hden_pos : 0 < G.constant * Real.rpow L (G.sidePower + 1) :=
        mul_pos G.constant_positive (Real.rpow_pos_of_pos (by linarith) _)
      exact (div_le_div_of_nonneg_left (Real.exp_pos L).le hden_pos hden_le).trans hmu
    have hKl : Kr ≤ stableLeadCoeff A / 4 * ‖Ze i‖ := by
      have h1 : 4 * Kr / stableLeadCoeff A ≤ Real.exp L / (C' * (1 + L) ^ 5) :=
        le_trans (le_max_right (max M 0) _) (hTgrow L hLgrow)
      have h2 : 4 * Kr / stableLeadCoeff A ≤ ‖Ze i‖ :=
        h1.trans (hG.trans (Complex.re_le_norm _))
      have h3 : 4 * Kr ≤ stableLeadCoeff A * ‖Ze i‖ := by
        have h4 := mul_le_mul_of_nonneg_right h2 hA0.le
        have h5 : 4 * Kr ≤ ‖Ze i‖ * stableLeadCoeff A := by
          rwa [div_mul_cancel₀ (4 * Kr) hA0.ne'] at h4
        linarith
      calc Kr ≤ stableLeadCoeff A * ‖Ze i‖ / 4 := by linarith
        _ = stableLeadCoeff A / 4 * ‖Ze i‖ := by ring
    have hq_split : q = (stableLeadCoeff A : ℂ) * Ze i +
        ((∑ l ∈ Finset.univ.filter (fun l => i < l), (c l : ℂ) * Ze l) + o) := by
      rw [hq_eq, hsplit, hciA]
      ring
    have hnorm_lb : stableLeadCoeff A / 2 * ‖Ze i‖ ≤ ‖q‖ := by
      rw [hq_split]
      have h1 : ‖(∑ l ∈ Finset.univ.filter (fun l => i < l), (c l : ℂ) * Ze l) + o‖ ≤
          stableLeadCoeff A / 2 * ‖Ze i‖ := by
        have h2 := norm_add_le
          (∑ l ∈ Finset.univ.filter (fun l => i < l), (c l : ℂ) * Ze l) o
        linarith only [h2, hSsum_norm, ho_norm, hKl]
      have h3 : ‖(stableLeadCoeff A : ℂ) * Ze i‖ = stableLeadCoeff A * ‖Ze i‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA0]
      have h4 := norm_add_le ((stableLeadCoeff A : ℂ) * Ze i +
        ((∑ l ∈ Finset.univ.filter (fun l => i < l), (c l : ℂ) * Ze l) + o))
        (-((∑ l ∈ Finset.univ.filter (fun l => i < l), (c l : ℂ) * Ze l) + o))
      rw [add_neg_cancel_right, norm_neg, h3] at h4
      linarith
    -- the clock lies in the requested sector
    have hq_re_lb : stableLeadCoeff A * (1 - 1 / (4 * (1 + B))) / C' * Real.exp L / (1 + L) ^ 5 -
        Kr ≤ q.re := by
      have h1 : stableLeadCoeff A * (1 - 1 / (4 * (1 + B))) / C' * Real.exp L / (1 + L) ^ 5 ≤
          stableLeadCoeff A * (1 - 1 / (4 * (1 + B))) * (Ze i).re := by
        calc stableLeadCoeff A * (1 - 1 / (4 * (1 + B))) / C' * Real.exp L / (1 + L) ^ 5
            = stableLeadCoeff A * (1 - 1 / (4 * (1 + B))) *
                (Real.exp L / (C' * (1 + L) ^ 5)) := by field_simp
          _ ≤ stableLeadCoeff A * (1 - 1 / (4 * (1 + B))) * (Ze i).re := by
              apply mul_le_mul_of_nonneg_left hG
              have h2 : (0 : ℝ) < 4 * (1 + B) := by positivity
              nlinarith only [hA0.le, hδ1.le]
      linarith only [h1, hreal]
    have hq_norm_ub : ‖q‖ ≤ 2 * stableLeadCoeff A * Real.exp 1 * Real.exp L + Kr := by
      have hZi_le : ‖Ze i‖ ≤ Real.exp (L + 1) := by
        rw [hZi_norm]
        apply Real.exp_le_exp.mpr
        have hLi := G.angular_real sign i i z le_rfl hz.1
        linarith only [(abs_le.mp hLi).2, herr]
      have h1 : ‖(stableLeadCoeff A : ℂ) * Ze i‖ ≤ stableLeadCoeff A * Real.exp (L + 1) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA0]
        exact mul_le_mul_of_nonneg_left hZi_le hA0.le
      have h2 : ‖(∑ l ∈ Finset.univ.filter (fun l => i < l), (c l : ℂ) * Ze l) + o‖ ≤
          stableLeadCoeff A / 2 * ‖Ze i‖ := by
        have h3 := norm_add_le
          (∑ l ∈ Finset.univ.filter (fun l => i < l), (c l : ℂ) * Ze l) o
        linarith only [h3, hSsum_norm, ho_norm, hKl]
      have h4 : ‖q‖ ≤ ‖(stableLeadCoeff A : ℂ) * Ze i‖ +
          ‖(∑ l ∈ Finset.univ.filter (fun l => i < l), (c l : ℂ) * Ze l) + o‖ := by
        rw [hq_split]
        exact norm_add_le _ _
      have h5 : ‖(∑ l ∈ Finset.univ.filter (fun l => i < l), (c l : ℂ) * Ze l) + o‖ ≤
          stableLeadCoeff A / 2 * Real.exp (L + 1) :=
        h2.trans (mul_le_mul_of_nonneg_left hZi_le (by positivity))
      have h6 : Real.exp (L + 1) = Real.exp 1 * Real.exp L := by
        rw [Real.exp_add]
        ring
      have h7 : stableLeadCoeff A * Real.exp (L + 1) +
          stableLeadCoeff A / 2 * Real.exp (L + 1) ≤
          2 * stableLeadCoeff A * Real.exp 1 * Real.exp L + Kr := by
        rw [h6]
        have h8 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
        have h9 : (0 : ℝ) ≤ Real.exp 1 * Real.exp L :=
          mul_nonneg (Real.exp_pos 1).le (Real.exp_pos L).le
        nlinarith only [hA0.le, h8, h9, hKr0]
      linarith only [h4, h1, h5, h7]
    have hq_mem : q ∈ clockSector threshold slope :=
      hTsec L hLsec q hq_re_lb hq_norm_ub
    -- the modulus dominates any fixed multiple of the leading real part
    have hcos : Real.cos (((G.determination sign i).logarithm i z).im) ≤
        (1 + 2 * C') * (G.epsilon i / (T.test r).path.rate i u) := by
      have hconst : G.constant ≤ C' := (T.geometry_bound r).trans (le_max_right 1 T.commonBound)
      exact leadFringe_cos_bound G hz herr hC'1 hconst
    have hratio_re : (Ze i).re ≤
        (1 + 2 * C') * (G.epsilon i / (T.test r).path.rate i u) * ‖Ze i‖ := by
      have h1 : (Ze i).re = Real.cos (((G.determination sign i).logarithm i z).im) * ‖Ze i‖ := by
        rw [hZi_norm]
        show (Complex.exp ((G.determination sign i).logarithm i z)).re =
          Real.cos (((G.determination sign i).logarithm i z).im) *
            Real.exp (((G.determination sign i).logarithm i z).re)
        rw [Complex.exp_re]
        ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right hcos (norm_nonneg _)
    have hmod : M * (Ze i).re ≤ ‖q‖ := by
      by_cases hM : M ≤ 0
      · have h1 : M * (Ze i).re ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hM hZi_pos.le
        linarith only [h1, norm_nonneg q]
      · have hMpos : 0 < M := lt_of_not_ge hM
        have hspd : 2 * (1 + 2 * C') * G.epsilon i * M / stableLeadCoeff A ≤
            (T.test r).path.rate i u := by
          have hε_le : G.epsilon i ≤ Emax := (T.test r).join_epsilon_guard i
          have h1 : 2 * (1 + 2 * C') * G.epsilon i * max M 0 / stableLeadCoeff A ≤ Rspd := by
            have h3 : 2 * (1 + 2 * C') * G.epsilon i * max M 0 ≤
                2 * (1 + 2 * C') * Emax * max M 0 := by
              have hk : 0 ≤ 2 * (1 + 2 * C') := by positivity
              have hm : 0 ≤ max M 0 := le_max_right _ _
              have hkm : 0 ≤ 2 * (1 + 2 * C') * max M 0 := mul_nonneg hk hm
              have hmain := mul_le_mul_of_nonneg_left hε_le hkm
              calc 2 * (1 + 2 * C') * G.epsilon i * max M 0
                  = (2 * (1 + 2 * C') * max M 0) * G.epsilon i := by ring
                _ ≤ (2 * (1 + 2 * C') * max M 0) * Emax := hmain
                _ = 2 * (1 + 2 * C') * Emax * max M 0 := by ring
            have h4 := div_le_div_of_nonneg_right h3 hA0.le
            exact h4.trans (by
              dsimp only [Rspd]
              exact le_max_right 0 _)
          have h2 : Rspd ≤ (T.test r).path.rate i u := hRspd
          simpa only [max_eq_left hMpos.le] using h1.trans h2
        have hspd2 : 2 * (1 + 2 * C') * G.epsilon i * M ≤
            (T.test r).path.rate i u * stableLeadCoeff A := by
          have h3 := mul_le_mul_of_nonneg_right hspd hA0.le
          have h4 : 2 * (1 + 2 * C') * G.epsilon i * M ≤
              (T.test r).path.rate i u * stableLeadCoeff A := by
            rwa [div_mul_cancel₀ (2 * (1 + 2 * C') * G.epsilon i * M) hA0.ne'] at h3
          linarith
        calc M * (Ze i).re
            ≤ M * ((1 + 2 * C') * (G.epsilon i / (T.test r).path.rate i u) * ‖Ze i‖) :=
              mul_le_mul_of_nonneg_left hratio_re hMpos.le
          _ = (M * (1 + 2 * C') * G.epsilon i / (T.test r).path.rate i u) * ‖Ze i‖ := by ring
          _ ≤ (stableLeadCoeff A / 2) * ‖Ze i‖ := by
              apply mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              rw [div_le_iff₀ hΛpos]
              nlinarith only [hspd2]
          _ ≤ ‖q‖ := hnorm_lb
    have hgrow : M ≤ (Ze i).re := by
      have h1 : max M 0 ≤ Real.exp L / (C' * (1 + L) ^ 5) :=
        le_trans (le_max_left (max M 0) _) (hTgrow L hLgrow)
      exact (le_max_left M 0).trans (h1.trans hG)
    exact ⟨hq_mem, hreal, hmod, hgrow⟩

end Hilbert16.OneRateLayers
