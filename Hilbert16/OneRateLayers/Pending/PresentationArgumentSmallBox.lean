import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartRoomGeometry
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.Retest.PrefixSupport
/-!
# Later small arguments of a flag presentation are small on far chart rooms inside a box
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/- Proof sketch. The proof of `presentation_argument_small` (`Pending/PresentationArgumentSmall.lean`) with the factor
bound used only at `T.ordinary.value z` for room points `z`, which lie in `box` by `hbox`. Fix `t` with
`¬ P.Early j t`, `ν := P.exponent t`, `f := flagFirstIndex ν`. `P.exponent_positive t` makes `ν ≠ 0` with first nonzero
entry positive (`exponentOfCoordinates`, lexicographic order), so `f < m`, `0 < ν ⟨f, _⟩`, `ν l = 0` for `l < f`, and
`j ≤ f` (`¬ Early`). `P.argument t x = exp (-∑ ν_l Z_l) * factor` with `Z_l = flagScales E (T.input z) l =
(T.geometry.determination sign j).scale l z` (`flagShiftFrom` at `0`, `flagScales_input_eq_scale` with the chart-room
background clause). By `chart_primary_dominance ν ⟨f, _⟩` (side weight from `T.side_weight_guard` and `hW`) and
`T.geometry.retained_buffer sign j ⟨f, _⟩ z`: `Re ∑ ν_l Z_l ≥ ν_f / 2 * exp L_f / (1 + L_f) ^ p` (`bufferPower ≤ p`).
Hence `‖P.argument t (T.input z)‖ ≤ K₁ * exp (-(ν_f / 2) * exp L_f / (1 + L_f) ^ p)` (`Complex.norm_exp`, `hK₁` at
`T.ordinary.value z ∈ box`, `complexOrdinaryPart (T.input z) = T.ordinary.value z`), which is `≤ δ` once `L_f ≥ T_t`
(`exp x / (1 + x) ^ p → ∞`). `H` := the union over the finitely many `t` with `f_t < m` of the dominance thresholds
and `(.logarithm ⟨f_t, _⟩, T_t)`. -/
private theorem presentationArgument_flagScaleVector_eq_fixed {m k : ℕ}
    (F : FlagSignature m k) (background : ComplexSpace m) (free : ComplexSpace k)
    (Z : Fin m → ℂ) (hfixed : flagScaleStep F background free Z = Z) :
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

private theorem presentationArgument_flagScales_input_eq_scale
    {E : FlagChartExtension C} {W : PacketRequest m n k b}
    (T : PacketTest F n b W) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain)
    (hbg : ∀ l, (T.geometry.determination sign j).background z l =
      E.background (T.ordinary.value z) l) (l : Fin m) :
    flagScales E (T.input z) l = (T.geometry.determination sign j).scale l z := by
  classical
  let D := T.geometry.determination sign j
  let Z : Fin m → ℂ := fun i => D.scale i z
  have hzD : z ∈ D.domain := T.geometry.domain_inside sign j hz
  have hord : complexOrdinaryPart (T.input z) = T.ordinary.value z := by
    funext i
    simp [complexOrdinaryPart, PacketTest.input]
  have hfree : complexFreePart (T.input z) = fun i => Complex.exp (T.path.freeLog z i) := by
    funext i
    simp [complexFreePart, PacketTest.input]
  have hfixed : flagScaleStep F (E.background (T.ordinary.value z))
      (fun i => Complex.exp (T.path.freeLog z i)) Z = Z := by
    funext i
    by_cases hnode : i ∈ Set.range F.freeNode
    · let r : Fin k := Classical.choose hnode
      have hr : F.freeNode r = i := by simpa [r] using Classical.choose_spec hnode
      have hlog := D.free_identity z hzD r
      have hchoose : Classical.choose hnode = r := F.freeNode.injective (by
        calc
          F.freeNode (Classical.choose hnode) = i := Classical.choose_spec hnode
          _ = F.freeNode r := hr.symm)
      have hval : Z i = Complex.exp (T.path.freeLog z r) := by
        dsimp [Z, BandDetermination.scale]
        rw [← hr, hlog]
      change (flagScaleStep F (E.background (T.ordinary.value z))
        (fun i => Complex.exp (T.path.freeLog z i)) Z) i = Z i
      simp only [flagScaleStep, dite_eq_left hnode]
      rw [hchoose]
      exact hval.symm
    · have hdep := D.dependency_identity z hzD i hnode
      have hdep' :
          (∑ q, (F.coefficient i q : ℂ) * Z q) + E.background (T.ordinary.value z) i =
            D.logarithm i z := by
        rw [← hbg i]
        simpa [Z, BandDetermination.scale] using hdep.symm
      have hexp := congrArg Complex.exp hdep'
      change (flagScaleStep F (E.background (T.ordinary.value z))
        (fun i => Complex.exp (T.path.freeLog z i)) Z) i = Z i
      simp only [flagScaleStep, dite_eq_right hnode]
      simpa [Z, BandDetermination.scale] using hexp
  change flagScaleVector F (E.background (complexOrdinaryPart (T.input z)))
      (complexFreePart (T.input z)) l = D.scale l z
  rw [hord, hfree]
  exact (congrFun (presentationArgument_flagScaleVector_eq_fixed F
    (E.background (T.ordinary.value z)) (fun i => Complex.exp (T.path.freeLog z i)) Z hfixed) l)

private theorem exponentOfCoordinates_neg_of_leading {m : ℕ} {v : Space m} {j : Fin m}
    (hj : v j < 0) (hzero : ∀ l, l < j → v l = 0) : exponentOfCoordinates m v < 0 := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    rw [← exponentOfCoordinates_zero (m + 1)]
    change toLex (v 0, exponentOfCoordinates m (Fin.tail v)) <
      toLex (0, exponentOfCoordinates m 0)
    apply Prod.Lex.toLex_lt_toLex.mpr
    by_cases hj0 : j = 0
    · exact Or.inl (by simpa [hj0] using hj)
    · have hjpos : 0 < j.val := by
        have hjne : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
        omega
      have hzeroHead : v 0 = 0 := hzero 0 (by exact hjpos)
      let j' : Fin m := ⟨j.val - 1, by omega⟩
      have hj' : j'.succ = j := by
        apply Fin.ext
        dsimp [j']
        omega
      refine Or.inr ⟨?_, ?_⟩
      · simp [hzeroHead]
      · rw [exponentOfCoordinates_zero m]
        exact ih (v := Fin.tail v) (j := j')
          (by simpa only [Fin.tail, hj'] using hj) (by
            intro l hl
            apply hzero l.succ
            rw [← hj']
            exact Fin.succ_lt_succ_iff.mpr hl)

private theorem flagFirstIndex_eq_of_exists {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) :
    flagFirstIndex ν = Nat.find h := by
  classical
  simp only [flagFirstIndex]
  exact dif_pos h

private theorem flagFirstIndex_lt_of_exists {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) : flagFirstIndex ν < m := by
  rw [flagFirstIndex_eq_of_exists h]
  exact (Nat.find_spec h).1

private theorem flagFirstIndex_ne_zero_of_exists {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) {hf : flagFirstIndex ν < m} :
    ν ⟨flagFirstIndex ν, hf⟩ ≠ 0 := by
  have hidx : (⟨flagFirstIndex ν, hf⟩ : Fin m) = ⟨Nat.find h, (Nat.find_spec h).1⟩ := by
    apply Fin.ext
    exact flagFirstIndex_eq_of_exists h
  intro hzero
  exact (Nat.find_spec h).2 (by rwa [hidx] at hzero)

private theorem flagFirstIndex_zero_of_lt {m : ℕ} {ν : Space m} {l : ℕ} (hl : l < m)
    (h : l < flagFirstIndex ν) : ν ⟨l, hl⟩ = 0 := by
  classical
  by_contra hne
  have hex : ∃ l' : ℕ, ∃ hl' : l' < m, ν ⟨l', hl'⟩ ≠ 0 := ⟨l, hl, hne⟩
  rw [flagFirstIndex_eq_of_exists hex] at h
  exact Nat.find_min hex h ⟨hl, hne⟩

private theorem flagFirstIndex_lt_of_pos {m : ℕ} {ν : Space m}
    (hpos : 0 < exponentOfCoordinates m ν) : flagFirstIndex ν < m := by
  have hne : ν = 0 → False := by
    intro h0
    rw [h0, exponentOfCoordinates_zero] at hpos
    exact lt_irrefl _ hpos
  have hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext fun l => h l.val l.isLt)
  exact flagFirstIndex_lt_of_exists hex

private theorem flagFirstIndex_pos {m : ℕ} {ν : Space m} (hpos : 0 < exponentOfCoordinates m ν)
    {hf : flagFirstIndex ν < m} : 0 < ν ⟨flagFirstIndex ν, hf⟩ := by
  have hne : ν = 0 → False := by
    intro h0
    rw [h0, exponentOfCoordinates_zero] at hpos
    exact lt_irrefl _ hpos
  have hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext fun l => h l.val l.isLt)
  have hnor : ν ⟨flagFirstIndex ν, hf⟩ ≠ 0 := flagFirstIndex_ne_zero_of_exists hex
  rcases lt_trichotomy (ν ⟨flagFirstIndex ν, hf⟩) 0 with hneg | heq | hgt
  · have hbefore : ∀ l, l < (⟨flagFirstIndex ν, hf⟩ : Fin m) → ν l = 0 := by
      intro l hl
      exact flagFirstIndex_zero_of_lt l.isLt hl
    have := exponentOfCoordinates_neg_of_leading hneg hbefore
    exact absurd this (not_lt.mpr hpos.le)
  · exact absurd heq hnor
  · exact hgt

private theorem eventually_mul_one_add_pow_le_exp (K : ℝ) (N : ℕ) :
    ∀ᶠ y : ℝ in atTop, K * (1 + y) ^ N ≤ Real.exp y := by
  have h1 : Tendsto (fun y : ℝ => (1 + y) ^ N * Real.exp (-(1 + y))) atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp
      (tendsto_atTop_add_const_left _ 1 tendsto_id)
  have h2 := h1.const_mul (|K| * Real.exp 1 + 1)
  rw [mul_zero] at h2
  filter_upwards [h2.eventually (gt_mem_nhds one_pos), eventually_ge_atTop 0]
    with y hy hy0
  have hpos : 0 ≤ (1 + y) ^ N := by positivity
  have e1 : Real.exp (-(1 + y)) = Real.exp (-1) * Real.exp (-y) := by
    rw [← Real.exp_add]
    ring_nf
  have hexp : 0 < Real.exp y := Real.exp_pos y
  have key : (|K| * Real.exp 1 + 1) * ((1 + y) ^ N * Real.exp (-1)) ≤ Real.exp y := by
    have := hy
    rw [e1] at this
    have h3 : Real.exp (-y) = (Real.exp y)⁻¹ := Real.exp_neg y
    rw [h3] at this
    have := mul_le_mul_of_nonneg_right this.le hexp.le
    rw [show (|K| * Real.exp 1 + 1) *
        ((1 + y) ^ N * (Real.exp (-1) * (Real.exp y)⁻¹)) * Real.exp y =
        (|K| * Real.exp 1 + 1) * ((1 + y) ^ N * Real.exp (-1)) by field_simp] at this
    linarith
  have h4 : K * (1 + y) ^ N ≤ |K| * (1 + y) ^ N :=
    mul_le_mul_of_nonneg_right (le_abs_self K) hpos
  have h5 : |K| * (1 + y) ^ N =
      (|K| * Real.exp 1) * ((1 + y) ^ N * Real.exp (-1)) := by
    rw [show |K| * Real.exp 1 * ((1 + y) ^ N * Real.exp (-1)) =
      |K| * (1 + y) ^ N * (Real.exp 1 * Real.exp (-1)) by ring,
      ← Real.exp_add]
    simp
  have h6 : (|K| * Real.exp 1) * ((1 + y) ^ N * Real.exp (-1)) ≤
      (|K| * Real.exp 1 + 1) * ((1 + y) ^ N * Real.exp (-1)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

private theorem complexOrdinaryPart_input {F : FlagSignature m k} {b : Space n}
    {W : PacketRequest m n k b} (T : PacketTest F n b W) (z : ℂ) :
    complexOrdinaryPart (T.input z) = T.ordinary.value z := by
  funext l
  simp [complexOrdinaryPart, PacketTest.input]

private theorem flagShiftFrom_zero {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    (ν : Space m) (x : ComplexSpace (n + k)) :
    flagShiftFrom E 0 ν x = Complex.exp (-∑ l : Fin m, (ν l : ℂ) * flagScales E x l) := by
  unfold flagShiftFrom
  have : (fun l : Fin m => (if 0 ≤ l.val then (ν l : ℂ) * flagScales E x l else 0)) =
      fun l => (ν l : ℂ) * flagScales E x l := by
    funext l
    simp
  rw [this]

/-- On far rooms of chart-room tests whose ordinary values stay in a box where the factors are bounded, every small
argument of a flag presentation that is not extracted at the band is as small as required.
Source: `08-mixed.tex:438–517`. -/
theorem presentation_argument_small_box {E : FlagChartExtension C} (P : FlagPresentation E)
    (box : Set (ComplexSpace n)) (W : PacketRequest m n k b) (K₁ : ℝ)
    (hK₁ : ∀ w ∈ box, ∀ t, ‖P.factor t w‖ ≤ K₁)
    (hW : ∀ t (h : flagFirstIndex (P.exponent t) < m),
      2 + 4 * ∑ l, |if l = ⟨flagFirstIndex (P.exponent t), h⟩ then 0
        else P.exponent t l / P.exponent t ⟨flagFirstIndex (P.exponent t), h⟩| ≤ W.minimumSideWeight)
    (M : ℝ) (p : ℕ) (ε : VanishingModulus) {δ : ℝ} (hδ : 0 < δ) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W, ChartTestRooms E T →
        (∀ sign (j : Fin m) z, z ∈ (T.geometry.room sign j).domain → T.ordinary.value z ∈ box) →
        T.geometry.constant ≤ M →
        T.geometry.bufferPower ≤ p → T.geometry.polylogPower ≤ p →
        (∀ u, T.geometry.commonStart ≤ u → T.geometry.error.value u ≤ ε.value u) →
        ∀ sign (j : Fin m) z, z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
          ∀ t, ¬ P.Early j.val t → ‖P.argument t (T.input z)‖ ≤ δ := by
  have hf_lt : ∀ t : Fin P.count, flagFirstIndex (P.exponent t) < m :=
    fun t => flagFirstIndex_lt_of_pos (P.exponent_positive t)
  let f : Fin P.count → Fin m := fun t => ⟨flagFirstIndex (P.exponent t), hf_lt t⟩
  have hpos : ∀ t : Fin P.count, 0 < P.exponent t (f t) :=
    fun t => flagFirstIndex_pos (P.exponent_positive t)
  have hlow : ∀ t : Fin P.count, ∀ l, l < f t → P.exponent t l = 0 :=
    fun t l hl => flagFirstIndex_zero_of_lt l.isLt hl
  have h_dom_ex : ∀ t : Fin P.count,
      ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
        ∀ {R : PacketRequest m n k b} (E : FlagChartExtension C) (T : PacketTest F n b R),
          ChartTestRooms E T →
          2 + 4 * ∑ l, |if l = f t then 0 else P.exponent t l / P.exponent t (f t)| ≤ T.geometry.sideWeight →
          T.geometry.constant ≤ M → T.geometry.bufferPower ≤ p → T.geometry.polylogPower ≤ p →
          (∀ u, T.geometry.commonStart ≤ u → T.geometry.error.value u ≤ ε.value u) →
          ∀ sign (j : Fin m) z, j ≤ f t → z ∈ (T.geometry.room sign j).domain →
            H.Ready T.path z.re →
            P.exponent t (f t) / 2 * ((T.geometry.determination sign j).scale (f t) z).re ≤
              (∑ l, (P.exponent t l : ℂ) * (T.geometry.determination sign j).scale l z).re :=
    fun t => chart_primary_dominance_of_start (P.exponent t) (f t) (hpos t) (hlow t) M p ε
  choose H_dom hH_dom_chart hH_dom using h_dom_ex
  let K₁' : ℝ := max K₁ 1
  have hK₁'pos : 0 < K₁' := lt_of_lt_of_le zero_lt_one (le_max_right K₁ 1)
  have hB_ex : ∀ t : Fin P.count, ∃ T_t : ℝ,
      ∀ y ≥ T_t, (2 / P.exponent t (f t) * Real.log (K₁' / δ)) * (1 + y) ^ p ≤ Real.exp y := by
    intro t
    obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp
      (eventually_mul_one_add_pow_le_exp (2 / P.exponent t (f t) * Real.log (K₁' / δ)) p)
    exact ⟨T₀, hT₀⟩
  choose T_t hT_t using hB_ex
  let comp_t : Fin P.count → List (RateExpression m × ℝ) :=
    fun t => (H_dom t).comparisons ++ [(RateExpression.logarithm (f t), max (T_t t) 0)]
  let all_comps : List (RateExpression m × ℝ) :=
    (List.finRange P.count).flatMap comp_t
  let H : RateThreshold m := ⟨all_comps⟩
  have hH_chart : ∀ e ∈ H.comparisons, ChartComparison e := by
    intro e he
    simp only [H, all_comps, List.mem_flatMap, List.mem_finRange, true_and] at he
    obtain ⟨t, ht⟩ := he
    simp only [comp_t, List.mem_append, List.mem_singleton] at ht
    rcases ht with h1 | h2
    · exact hH_dom_chart t e h1
    · subst h2
      exact Or.inl ⟨f t, rfl⟩
  refine ⟨H, hH_chart, ?_⟩
  intro T hT hbox hM hbp hplp herr sign j z hz hr t hEarly
  have hr_dom : (H_dom t).Ready T.path z.re := by
    intro e he
    apply hr
    simp only [H, all_comps, List.mem_flatMap, List.mem_finRange, true_and, comp_t]
    exact ⟨t, List.mem_append_left _ he⟩
  have hr_thresh : max (T_t t) 0 ≤ T.path.referenceLog (f t) z.re := by
    have := hr (RateExpression.logarithm (f t), max (T_t t) 0) ?_
    · change max (T_t t) 0 ≤ (RateExpression.logarithm (f t)).eval T.path z.re at this
      exact this
    · simp only [H, all_comps, List.mem_flatMap, List.mem_finRange, true_and, comp_t]
      exact ⟨t, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩
  have hjf : j ≤ f t := by
    change ¬ flagFirstIndex (P.exponent t) < j.val at hEarly
    exact Fin.le_def.mpr (not_lt.mp hEarly)
  have hw_t : 2 + 4 * ∑ l, |if l = f t then 0 else P.exponent t l / P.exponent t (f t)| ≤
      T.geometry.sideWeight :=
    (hW t (hf_lt t)).trans T.side_weight_guard
  have h_dom_step := hH_dom t E T hT hw_t hM hbp hplp herr sign j z hjf hz hr_dom
  set L_f := T.path.referenceLog (f t) z.re
  have href : 1 < L_f := T.geometry.reference_positive sign j (f t) z.re hz.1
  have h1p_gt1 : 1 ≤ 1 + L_f := by linarith
  have hpow_le : (1 + L_f) ^ T.geometry.bufferPower ≤ (1 + L_f) ^ p :=
    pow_le_pow_right₀ h1p_gt1 hbp
  have hdiv : Real.exp L_f / (1 + L_f) ^ p ≤ Real.exp L_f / (1 + L_f) ^ T.geometry.bufferPower :=
    div_le_div_of_nonneg_left (Real.exp_pos L_f).le (pow_pos (by linarith) _) hpow_le
  have hbuf : Real.exp L_f / (1 + L_f) ^ T.geometry.bufferPower ≤
      ((T.geometry.determination sign j).scale (f t) z).re := by
    have hret := T.geometry.retained_buffer sign j (f t) z hjf hz
    exact hret
  have hbuf' : Real.exp L_f / (1 + L_f) ^ p ≤ ((T.geometry.determination sign j).scale (f t) z).re :=
    hdiv.trans hbuf
  have hpos_half : 0 < P.exponent t (f t) / 2 := by linarith [hpos t]
  have hdom_lower : (P.exponent t (f t) / 2) * (Real.exp L_f / (1 + L_f) ^ p) ≤
      (P.exponent t (f t) / 2) * ((T.geometry.determination sign j).scale (f t) z).re :=
    mul_le_mul_of_nonneg_left hbuf' hpos_half.le
  have hcomb : (P.exponent t (f t) / 2) * (Real.exp L_f / (1 + L_f) ^ p) ≤
      (∑ l, (P.exponent t l : ℂ) * (T.geometry.determination sign j).scale l z).re :=
    hdom_lower.trans h_dom_step
  have hTt_le : T_t t ≤ L_f := le_of_max_le_left hr_thresh
  have hT_eval := hT_t t L_f hTt_le
  have hpow_pos : 0 < (1 + L_f) ^ p := pow_pos (by linarith) _
  have hB_le : 2 / P.exponent t (f t) * Real.log (K₁' / δ) ≤ Real.exp L_f / (1 + L_f) ^ p := by
    rw [le_div_iff₀ hpow_pos]
    exact hT_eval
  have hlog_le : Real.log (K₁' / δ) ≤
      (P.exponent t (f t) / 2) * (Real.exp L_f / (1 + L_f) ^ p) := by
    have hmul : (P.exponent t (f t) / 2) * (2 / P.exponent t (f t) * Real.log (K₁' / δ)) ≤
        (P.exponent t (f t) / 2) * (Real.exp L_f / (1 + L_f) ^ p) :=
      mul_le_mul_of_nonneg_left hB_le hpos_half.le
    have hid : (P.exponent t (f t) / 2) * (2 / P.exponent t (f t) * Real.log (K₁' / δ)) =
        Real.log (K₁' / δ) := by
      calc (P.exponent t (f t) / 2) * (2 / P.exponent t (f t) * Real.log (K₁' / δ))
        _ = ((P.exponent t (f t) / 2) * (2 / P.exponent t (f t))) * Real.log (K₁' / δ) := by ring
        _ = 1 * Real.log (K₁' / δ) := by
          congr 1
          field_simp
          exact div_self (hpos t).ne'
        _ = Real.log (K₁' / δ) := one_mul _
    rwa [hid] at hmul
  have hlog_comb : Real.log (K₁' / δ) ≤
      (∑ l, (P.exponent t l : ℂ) * (T.geometry.determination sign j).scale l z).re :=
    hlog_le.trans hcomb
  have hneg_le : - (∑ l, (P.exponent t l : ℂ) * (T.geometry.determination sign j).scale l z).re ≤
      - Real.log (K₁' / δ) := neg_le_neg hlog_comb
  have hdiv_pos' : 0 < δ / K₁' := div_pos hδ hK₁'pos
  have hlog_neg : - Real.log (K₁' / δ) = Real.log (δ / K₁') := by
    rw [← Real.log_inv, inv_div]
  rw [hlog_neg] at hneg_le
  have hexp_le : Real.exp (- (∑ l, (P.exponent t l : ℂ) *
      (T.geometry.determination sign j).scale l z).re) ≤ δ / K₁' := by
    have h1 := Real.exp_le_exp.mpr hneg_le
    rwa [Real.exp_log hdiv_pos'] at h1
  have harg : P.argument t (T.input z) =
      Complex.exp (-∑ l, (P.exponent t l : ℂ) * (T.geometry.determination sign j).scale l z) *
        P.factor t (T.ordinary.value z) := by
    simp only [FlagPresentation.argument]
    rw [flagShiftFrom_zero E (P.exponent t) (T.input z)]
    rw [complexOrdinaryPart_input T z]
    have hsum : (∑ l : Fin m, (P.exponent t l : ℂ) * flagScales E (T.input z) l) =
        ∑ l : Fin m, (P.exponent t l : ℂ) * (T.geometry.determination sign j).scale l z := by
      apply Finset.sum_congr rfl
      intro l _
      rw [presentationArgument_flagScales_input_eq_scale T hz (hT.1 sign j z hz) l]
    rw [hsum]
  rw [harg, norm_mul, Complex.norm_exp]
  have hre : (-∑ l, (P.exponent t l : ℂ) *
      (T.geometry.determination sign j).scale l z).re =
      - (∑ l, (P.exponent t l : ℂ) * (T.geometry.determination sign j).scale l z).re := by
    simp only [Complex.neg_re]
  rw [hre]
  have hfac : ‖P.factor t (T.ordinary.value z)‖ ≤ K₁' :=
    (hK₁ (T.ordinary.value z) (hbox sign j z hz) t).trans (le_max_left K₁ 1)
  have hnorm_nonneg : 0 ≤ ‖P.factor t (T.ordinary.value z)‖ := norm_nonneg _
  calc Real.exp (- (∑ l, (P.exponent t l : ℂ) * (T.geometry.determination sign j).scale l z).re) *
      ‖P.factor t (T.ordinary.value z)‖
    _ ≤ (δ / K₁') * K₁' := mul_le_mul hexp_le hfac hnorm_nonneg hdiv_pos'.le
    _ = δ := div_mul_cancel₀ δ hK₁'pos.ne'

end Hilbert16.OneRateLayers
