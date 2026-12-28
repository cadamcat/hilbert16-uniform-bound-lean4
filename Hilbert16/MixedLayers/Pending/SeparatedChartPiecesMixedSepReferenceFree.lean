import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagCalculus.BackgroundReevaluation
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.BackgroundStability
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.Pending.RegimeFacts
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedPresentation
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.ComplexifyBall
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

open scoped Topology

/-- Concatenation of an ordinary and a free point is continuous. -/
private theorem sepRef_continuous_append (p q : ℕ) :
    Continuous (fun z : Space p × Space q => (Fin.append z.1 z.2 : Space (p + q))) := by
  apply continuous_pi
  intro i
  induction i using Fin.addCases with
  | left j =>
    exact ((continuous_apply j).comp continuous_fst).congr
      fun z => (Fin.append_left z.1 z.2 j).symm
  | right j =>
    exact ((continuous_apply j).comp continuous_snd).congr
      fun z => (Fin.append_right z.1 z.2 j).symm

/-- The parts of a concatenated point. -/
private theorem sepRef_parts (t : Space n) (s : Space k) :
    (fun j : Fin n => (Fin.append t s : Space (n + k)) (Fin.castAdd k j)) = t ∧
      (fun j : Fin k => (Fin.append t s : Space (n + k)) (Fin.natAdd n j)) = s :=
  ⟨funext fun j => Fin.append_left t s j, funext fun j => Fin.append_right t s j⟩

/-- A concatenation of an ordinary point and a free point lies in the flag domain. -/
private theorem sepRef_mem_domain {t : Space n} {s : Space k} (ht : t ∈ D.ordinaryDomain)
    (hs : s ∈ D.freeDomain) :
    (fun j : Fin n => (Fin.append t s : Space (n + k)) (Fin.castAdd k j)) ∈ D.ordinaryDomain ∧
      (fun j : Fin k => (Fin.append t s : Space (n + k)) (Fin.natAdd n j)) ∈ D.freeDomain := by
  obtain ⟨h1, h2⟩ := sepRef_parts t s
  rw [h1, h2]
  exact ⟨ht, hs⟩

/-- Each flag scale is continuous at points of the flag domain. -/
private theorem sepRef_scale_continuousAt {x : Space (n + k)}
    (hx : (fun j : Fin n => x (Fin.castAdd k j)) ∈ D.ordinaryDomain ∧
      (fun j : Fin k => x (Fin.natAdd n j)) ∈ D.freeDomain) (i : Fin m) :
    ContinuousAt (fun y : Space (n + k) => D.scale y i) x :=
  (continuous_apply i).continuousAt.comp (D.scale_analytic x hx).continuousAt

/-- The ordinary remainder of a clock is continuous on the ordinary domain. -/
private theorem sepRef_clockOrd_continuousAt {r : ℕ} {P : Fin r → PrimaryCombination D}
    (c : ClockExpression D r P) {t : Space n} (ht : t ∈ D.ordinaryDomain) :
    ContinuousAt (clockOrdinaryPart c) t := by
  cases c with
  | primary i => exact ((P i).ordinary.analytic t ht).continuousAt
  | ordinary v => exact (v.analytic t ht).continuousAt

private theorem sepRef_clockOrd_contOn {r : ℕ} {P : Fin r → PrimaryCombination D}
    (c : ClockExpression D r P) : ContinuousOn (clockOrdinaryPart c) D.ordinaryDomain :=
  fun t ht => (sepRef_clockOrd_continuousAt c ht).continuousWithinAt

/-- A clock is its coefficient combination of flag scales plus its ordinary remainder. -/
private theorem sepRef_clock_eval {r : ℕ} {P : Fin r → PrimaryCombination D}
    (c : ClockExpression D r P) (x : Space (n + k)) :
    c.eval x = ∑ l, clockCoefficients c l * D.scale x l +
      clockOrdinaryPart c (fun j : Fin n => x (Fin.castAdd k j)) := by
  cases c with
  | primary i =>
    simp [ClockExpression.eval, PrimaryCombination.eval, clockCoefficients, clockOrdinaryPart]
  | ordinary v =>
    simp [ClockExpression.eval, clockCoefficients, clockOrdinaryPart]

/-- A clock at a concatenated point, divided by a nonzero flag scale. -/
private theorem sepRef_eval_split {r : ℕ} {P : Fin r → PrimaryCombination D}
    (c : ClockExpression D r P) (s : Space k) {t : Space n} {i0 : Fin m}
    (hZ : D.scale (Fin.append t s) i0 ≠ 0) :
    c.eval (Fin.append t s) = D.scale (Fin.append t s) i0 *
      (∑ l, clockCoefficients c l * (D.scale (Fin.append t s) l / D.scale (Fin.append t s) i0)) +
        clockOrdinaryPart c t := by
  rw [sepRef_clock_eval, (sepRef_parts t s).1, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  field_simp

/-- The free part of the reference sequence. -/
private def sepRefFree (D : RealFlagCoordinates F n b) (q : ℕ) : Space k :=
  fun j => D.reference q (Fin.natAdd n j)

/-- The background variation of the flag reproduces the actual flag scales at the reference free part. -/
private theorem sepRef_variation_scale (D : RealFlagCoordinates F n b) (q : ℕ) {t : Space n}
    (ht : t ∈ D.ordinaryDomain) :
    (FlagSequence.backgroundVariation D.flag).scale q (D.background t) =
      fun i => D.scale (Fin.append t (sepRefFree D q)) i := by
  have hs : sepRefFree D q ∈ D.freeDomain := D.reference_free q
  have hsplit : (Fin.append (fun j : Fin n => D.reference q (Fin.castAdd k j))
      (fun j : Fin k => D.reference q (Fin.natAdd n j)) : Space (n + k)) = D.reference q :=
    Fin.append_castAdd_natAdd
  have hfreeRef : ∀ l : Fin k, D.scale (D.reference q) (F.freeNode l) = sepRefFree D q l := by
    intro l
    conv_lhs => rw [← hsplit]
    exact D.free_identity _ (D.reference_ordinary q) _ hs l
  have key := RealBackgroundVariation.unique_scales (FlagSequence.backgroundVariation D.flag) q
    (D.background t) (fun i => D.scale (Fin.append t (sepRefFree D q)) i)
    (fun i => D.positive t ht _ hs i)
    (by
      intro l
      show D.scale (Fin.append t (sepRefFree D q)) (F.freeNode l) = D.flag.scale q (F.freeNode l)
      rw [D.reference_scale q, D.free_identity t ht _ hs l, hfreeRef l])
    (by
      intro i hi
      exact D.dependency t ht _ hs i hi)
  exact key.symm

/-- Scale ratios along the background filter: the sum of the clock coefficients times the ratios tends to the leading coefficient. -/
private theorem sepRef_ratio_tendsto {α : Type*} {F' : Filter α} (g : α → Fin m → ℝ)
    (hg : ∀ p l, 0 < g p l) (i : Fin m) (c : Fin m → ℝ) (hc : ∀ l, l < i → c l = 0)
    (hsep : ∀ l, i < l → Tendsto (fun p => g p l / g p i) F' (𝓝 0)) :
    Tendsto (fun p => ∑ l, c l * (g p l / g p i)) F' (𝓝 (c i)) := by
  have key : ∀ l, Tendsto (fun p => c l * (g p l / g p i)) F' (𝓝 (if l = i then c i else 0)) := by
    intro l
    rcases lt_trichotomy l i with hl | rfl | hl
    · rw [if_neg (ne_of_lt hl)]
      have hfun : (fun p => c l * (g p l / g p i)) = fun _ => (0 : ℝ) := by
        funext p
        rw [hc l hl, zero_mul]
      rw [hfun]
      exact tendsto_const_nhds
    · rw [if_pos rfl]
      have hfun : (fun p => c l * (g p l / g p l)) = fun _ => c l := by
        funext p
        rw [div_self (hg p l).ne', mul_one]
      rw [hfun]
      exact tendsto_const_nhds
    · rw [if_neg (ne_of_gt hl)]
      have := (hsep l hl).const_mul (c l)
      simpa using this
  have hsum := tendsto_finsetSum Finset.univ (fun l _ => key l)
  convert hsum using 2
  simp

/-- A bound of a continuous function on a compact set. -/
private theorem sepRef_bound_on_compact {K' : Set (Space n)} (hK : IsCompact K') {f : Space n → ℝ}
    (hf : ContinuousOn f K') : ∃ B : ℝ, ∀ t ∈ K', |f t| ≤ B := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf
  exact ⟨B, fun t ht => by simpa using hB t ht⟩

/-- A finite sum of functions continuous at a point is continuous there. -/
private theorem sepRef_contAt_sum {ι α : Type*} [Fintype ι] [TopologicalSpace α] {f : ι → α → ℝ} {x : α}
    (h : ∀ l, ContinuousAt (f l) x) : ContinuousAt (fun z => ∑ l, f l z) x := by
  unfold ContinuousAt
  exact tendsto_finsetSum _ (fun l _ => h l)

/-- Clock values at a concatenated point depend continuously on the free and ordinary parts. -/
private theorem sepRef_eval_continuousAt {r : ℕ} {P : Fin r → PrimaryCombination D}
    (c : ClockExpression D r P) {s0 : Space k} {t0 : Space n} (ht : t0 ∈ D.ordinaryDomain)
    (hs : s0 ∈ D.freeDomain) :
    ContinuousAt (fun z : Space k × Space n => c.eval (Fin.append z.2 z.1)) (s0, t0) := by
  have hΨ : Continuous (fun z : Space k × Space n => (Fin.append z.2 z.1 : Space (n + k))) :=
    (sepRef_continuous_append n k).comp continuous_swap
  have hmem := sepRef_mem_domain ht hs
  have hfun : (fun z : Space k × Space n => c.eval (Fin.append z.2 z.1)) =
      fun z => (∑ l, clockCoefficients c l * D.scale (Fin.append z.2 z.1) l) +
        clockOrdinaryPart c (fun j : Fin n => (Fin.append z.2 z.1 : Space (n + k)) (Fin.castAdd k j)) := by
    funext z
    exact sepRef_clock_eval c _
  rw [hfun]
  apply ContinuousAt.add
  · apply sepRef_contAt_sum
    intro l
    exact continuousAt_const.mul
      (ContinuousAt.comp_of_eq (sepRef_scale_continuousAt hmem l) hΨ.continuousAt rfl)
  · have hord : Continuous (fun z : Space k × Space n =>
        (fun j : Fin n => (Fin.append z.2 z.1 : Space (n + k)) (Fin.castAdd k j))) :=
      (continuous_pi fun j => continuous_apply (Fin.castAdd k j)).comp hΨ
    exact ContinuousAt.comp_of_eq (sepRef_clockOrd_continuousAt c ht) hord.continuousAt
      (sepRef_parts t0 s0).1

/-- Beyond some threshold the clock lies in the sector of comparable clocks. -/
private theorem sepRef_sector (threshold slope : ℝ) :
    ∃ M0 : ℝ, ∀ x : ℝ, M0 ≤ x → threshold < x ∧ slope * Real.log x < x := by
  have hpos : (0 : ℝ) < 1 / (|slope| + 1) := by positivity
  have hlog := Real.isLittleO_log_id_atTop.def (c := 1 / (|slope| + 1)) hpos
  obtain ⟨M1, hM1⟩ := Filter.eventually_atTop.1 hlog
  refine ⟨max (max M1 (threshold + 1)) 1, fun x hx => ?_⟩
  have h1 : M1 ≤ x := le_trans (le_trans (le_max_left M1 (threshold + 1)) (le_max_left _ 1)) hx
  have h2 : threshold + 1 ≤ x :=
    le_trans (le_trans (le_max_right M1 (threshold + 1)) (le_max_left _ 1)) hx
  have h3 : 1 ≤ x := le_trans (le_max_right _ 1) hx
  have hxpos : 0 < x := by linarith
  have hb := hM1 x h1
  simp only [id, Real.norm_eq_abs, abs_of_pos hxpos] at hb
  constructor
  · linarith
  · have hpos' : 0 < |slope| + 1 := by positivity
    calc slope * Real.log x ≤ |slope * Real.log x| := le_abs_self _
      _ = |slope| * |Real.log x| := abs_mul _ _
      _ ≤ |slope| * (1 / (|slope| + 1) * x) := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ < x := by
        rw [show |slope| * (1 / (|slope| + 1) * x) = |slope| * x / (|slope| + 1) by ring,
          div_lt_iff₀ hpos']
        nlinarith [abs_nonneg slope]

/-- The first clock: coefficients vanish below its leading node and are positive there. -/
private theorem sepRef_clock_lead (A : PrimitiveFlagMap (.mixed S C) D) :
    (∀ l, l < mixedLeadNode A → clockCoefficients (A.clockExpression 0) l = 0) ∧
      0 < clockCoefficients (A.clockExpression 0) (mixedLeadNode A) := by
  have hcoef : ∀ l, clockCoefficients (A.clockExpression 0) l = (mixedPrimary A).coefficient l := by
    intro l
    have hclock : A.clockExpression 0 = .primary (mixed_first_clock_primary A).choose :=
      (mixed_first_clock_primary A).choose_spec
    rw [hclock]
    rfl
  constructor
  · intro l hl
    rw [hcoef]
    exact (mixedPrimary A).positive_leading.choose_spec.2 l hl
  · rw [hcoef]
    exact mixedLeadCoeff_pos A

/-- The detuning coefficients vanish below its leading node. -/
private theorem sepRef_detuning_below (A : PrimitiveFlagMap (.mixed S C) D) (c₀ : ℝ)
    {l : Fin m} (hl : l < mixedDetuningNode A c₀) : mixedDetuningCoeff A c₀ l = 0 := by
  classical
  by_contra hne
  have hmin : leadIndex (mixedDetuningCoeff A c₀) ≤ (l : WithTop (Fin m)) := by
    unfold leadIndex
    exact Finset.min_le (by simpa using hne)
  unfold mixedDetuningNode at hl
  generalize hI : leadIndex (mixedDetuningCoeff A c₀) = I at hl hmin
  cases I with
  | top => simp at hmin
  | coe j =>
    change l < j at hl
    exact absurd hl (not_lt.2 (WithTop.coe_le_coe.1 hmin))

/-- The real estimates of the comparability inequalities at one point of the chart ball. -/
private theorem sepRef_real_bounds {Z gL gH oL oH c δ M1 BL BH : ℝ}
    (hZ : 0 < Z) (hc : 0 < c) (hδ : 0 < δ)
    (hgL : c / 2 < gL) (hgH : |gH| < δ * c / 8)
    (hoL : |oL| ≤ BL) (hoH : |oH| ≤ BH)
    (h4L : 4 * BL ≤ Z * c) (h4M : 4 * M1 ≤ Z * c) (h8H : 8 * BH ≤ Z * (δ * c)) :
    M1 ≤ Z * gL + oL ∧ |Z * gH + oH| < δ * (Z * gL + oL) := by
  obtain ⟨hoL1, hoL2⟩ := abs_le.1 hoL
  have hA : Z * (c / 2) < Z * gL := mul_lt_mul_of_pos_left hgL hZ
  have hL : Z * c / 4 ≤ Z * gL + oL := by linarith
  have hM : M1 ≤ Z * gL + oL := by linarith
  refine ⟨hM, ?_⟩
  have hB : |Z * gH| < Z * (δ * c / 8) := by
    rw [abs_mul, abs_of_pos hZ]
    exact mul_lt_mul_of_pos_left hgH hZ
  have hC : |Z * gH + oH| ≤ |Z * gH| + |oH| := abs_add_le _ _
  have hD : δ * (Z * c / 4) ≤ δ * (Z * gL + oL) := mul_le_mul_of_nonneg_left hL hδ.le
  nlinarith

/-- The complexified real vector has the same norm. -/
private theorem sepRef_complexify_norm {p : ℕ} (x : Space p) : ‖complexify x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro j
    simpa only [complexify, Complex.norm_real, Real.norm_eq_abs] using norm_le_pi_norm x j
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (complexify x))).mpr
    intro j
    simpa only [complexify, Complex.norm_real, Real.norm_eq_abs] using norm_le_pi_norm (complexify x) j

private theorem sepRef_complexify_sub {p : ℕ} (x y : Space p) :
    complexify x - complexify y = complexify (x - y) := by
  funext j
  simp [complexify]

private theorem sepRef_complexify_real_sum {ι p : ℕ} (c : Fin ι → ℝ) (f : Fin ι → Space p) :
    ∑ j, (c j : ℂ) • complexify (f j) = complexify (∑ j, c j • f j) := by
  funext i
  simp [complexify, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum,
    Complex.ofReal_mul]

private theorem sepRef_flagScaleVector_eq_fixed {m k : ℕ} (F : FlagSignature m k)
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

private theorem sepRef_flagScales_real_at {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {D : RealFlagCoordinates F n b} (E : FlagChartExtension D)
    {x : Space (n + k)} (hx : x ∈ flagRealDomain E D.freeDomain) :
    flagScales E (complexify x) = complexify (D.scale x) := by
  classical
  let t : Space n := fun j => x (Fin.castAdd k j)
  let s : Space k := fun j => x (Fin.natAdd n j)
  have ht : t ∈ Metric.ball b E.radius := hx.1
  have hs : s ∈ D.freeDomain := hx.2
  have hsplit : Fin.append t s = x := Fin.append_castAdd_natAdd
  have hordinary : t ∈ D.ordinaryDomain := by
    apply E.ball_inside
    exact Metric.ball_subset_closedBall ht
  have hbackground : E.background (complexify t) = complexify (D.background t) := by
    funext i
    exact E.real_agreement t ht i
  have hfree : ∀ l, D.scale x (F.freeNode l) = s l := by
    intro l
    rw [← hsplit]
    exact D.free_identity t hordinary s hs l
  have hfixed :
      flagScaleStep F (E.background (complexify t)) (complexify s)
        (complexify (D.scale x)) = complexify (D.scale x) := by
    funext i
    by_cases hnode : i ∈ Set.range F.freeNode
    · let l : Fin k := Classical.choose hnode
      have hl : F.freeNode l = i := by simpa [l] using Classical.choose_spec hnode
      have hval : D.scale x i = s l := by
        rw [← hl]
        exact hfree l
      simp only [flagScaleStep, dite_eq_left hnode]
      rw [show Classical.choose hnode = l from rfl]
      change (s l : ℂ) = (D.scale x i : ℂ)
      rw [hval]
    · have hdep := D.dependency t hordinary s hs i hnode
      have hdepX : Real.log (D.scale x i) =
          ∑ j, F.coefficient i j * D.scale x j + D.background t i := by
        simpa [hsplit] using hdep
      have hposx : 0 < D.scale x i := by
        rw [← hsplit]
        exact D.positive t hordinary s hs i
      have hsum :
          (∑ j, (F.coefficient i j : ℂ) * (D.scale x j : ℂ)) =
            ((∑ j, F.coefficient i j * D.scale x j : ℝ) : ℂ) := by
        simp only [Complex.ofReal_sum, Complex.ofReal_mul]
      have hexp :
          Complex.exp
              ((∑ j, (F.coefficient i j : ℂ) * (D.scale x j : ℂ)) +
                E.background (complexify t) i) = (D.scale x i : ℂ) := by
        rw [hsum, hbackground]
        simp only [complexify]
        have hcast := congrArg (fun r : ℝ => (r : ℂ)) hdepX
        rw [← Complex.ofReal_add, ← hcast, ← Complex.ofReal_exp,
          Real.exp_log hposx]
      simpa [flagScaleStep, hnode, complexify] using hexp
  rw [show flagScales E (complexify x) =
      flagScaleVector F (E.background (complexOrdinaryPart (complexify x)))
        (complexFreePart (complexify x)) from rfl]
  have hparts : complexOrdinaryPart (complexify x) = complexify t := by
    funext i
    rfl
  have hfreeparts : complexFreePart (complexify x) = complexify s := by
    funext i
    rfl
  rw [hparts, hfreeparts, hbackground]
  exact sepRef_flagScaleVector_eq_fixed F (complexify (D.background t)) (complexify s)
    (complexify (D.scale x)) (by simpa [hbackground] using hfixed)

private theorem sepRef_flagComplexClock_real_at {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {D : RealFlagCoordinates F n b} (E : FlagChartExtension D)
    {r : ℕ} {P : Fin r → PrimaryCombination D}
    (c : ClockExpression D r P)
    (o : FlagOrdinaryExtension E (clockOrdinaryPart c))
    {x : Space (n + k)} (hx : x ∈ flagRealDomain E D.freeDomain) :
    flagComplexClock E c o (complexify x) = (c.eval x : ℂ) := by
  classical
  let t : Space n := fun j => x (Fin.castAdd k j)
  have ht : t ∈ Metric.ball b E.radius := hx.1
  have hordpart : complexOrdinaryPart (complexify x) = complexify t := by
    funext j
    rfl
  have hscales := sepRef_flagScales_real_at E hx
  cases c with
  | primary i =>
      simp [flagComplexClock, clockCoefficients, clockOrdinaryPart,
        ClockExpression.eval, PrimaryCombination.eval, hordpart, hscales,
        o.real_agreement t ht, Complex.ofReal_sum, Complex.ofReal_mul, t, complexify]
  | ordinary v =>
      simp [flagComplexClock, clockCoefficients, clockOrdinaryPart,
        ClockExpression.eval, hordpart, o.real_agreement t ht, t]

/-- The projection of a complexified mixed direction to its coefficient point. -/
private theorem sepRef_mixedDirection_snd
    (v : MixedArguments S.left.count S.right.count S.ordinaryDimension) :
    (mixedDirection v).2 = (complexify v.2.2.1, complexify v.2.2.2.1,
      ((v.2.2.2.2.1 : ℝ) : ℂ), complexify v.2.2.2.2.2) := rfl

/-- The coefficient point of the complex layout of a real kernel argument is the complexified real layout. -/
private theorem sepRef_mixedComplexLayout_snd (C : MixedCertificate K S) (y : Space a) :
    (mixedComplexLayout C (complexify y)).2 =
      (complexify (C.layout y).2.2.1, complexify (C.layout y).2.2.2.1,
        (((C.layout y).2.2.2.2.1 : ℝ) : ℂ), complexify (C.layout y).2.2.2.2.2) := by
  classical
  have hdecomp : y = ∑ j, y j • (Pi.single j (1 : ℝ)) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul]
  have hmap : C.layout y = ∑ j, y j • C.layout (Pi.single j (1 : ℝ)) := by
    calc C.layout y = C.layout (∑ j, y j • (Pi.single j (1 : ℝ))) := congrArg C.layout hdecomp
      _ = ∑ j, C.layout (y j • (Pi.single j (1 : ℝ))) := map_sum C.layout _ _
      _ = ∑ j, y j • C.layout (Pi.single j (1 : ℝ)) := by
        apply Finset.sum_congr rfl
        intro j _
        exact C.layout.map_smul (y j) (Pi.single j (1 : ℝ))
  have hE : (C.layout y).2.2.1 = ∑ j, y j • (C.layout (Pi.single j (1 : ℝ))).2.2.1 := by
    rw [hmap]
    simp only [Prod.snd_sum, Prod.fst_sum, Prod.smul_snd, Prod.smul_fst]
  have hDd : (C.layout y).2.2.2.1 = ∑ j, y j • (C.layout (Pi.single j (1 : ℝ))).2.2.2.1 := by
    rw [hmap]
    simp only [Prod.snd_sum, Prod.fst_sum, Prod.smul_snd, Prod.smul_fst]
  have hZ : (C.layout y).2.2.2.2.1 = ∑ j, y j • (C.layout (Pi.single j (1 : ℝ))).2.2.2.2.1 := by
    rw [hmap]
    simp only [Prod.snd_sum, Prod.fst_sum, Prod.smul_snd, Prod.smul_fst]
  have hH : (C.layout y).2.2.2.2.2 = ∑ j, y j • (C.layout (Pi.single j (1 : ℝ))).2.2.2.2.2 := by
    rw [hmap]
    simp only [Prod.snd_sum, Prod.fst_sum, Prod.smul_snd, Prod.smul_fst]
  have eA : complexify (C.layout y).2.2.1 =
      ∑ j, (y j : ℂ) • complexify (C.layout (Pi.single j (1 : ℝ))).2.2.1 := by
    rw [hE]
    exact (sepRef_complexify_real_sum (fun j => y j)
      (fun j => (C.layout (Pi.single j (1 : ℝ))).2.2.1)).symm
  have eD : complexify (C.layout y).2.2.2.1 =
      ∑ j, (y j : ℂ) • complexify (C.layout (Pi.single j (1 : ℝ))).2.2.2.1 := by
    rw [hDd]
    exact (sepRef_complexify_real_sum (fun j => y j)
      (fun j => (C.layout (Pi.single j (1 : ℝ))).2.2.2.1)).symm
  have eZ : (((C.layout y).2.2.2.2.1 : ℝ) : ℂ) =
      ∑ j, (y j : ℂ) * (((C.layout (Pi.single j (1 : ℝ))).2.2.2.2.1 : ℝ) : ℂ) := by
    rw [hZ, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp [smul_eq_mul]
  have eH : complexify (C.layout y).2.2.2.2.2 =
      ∑ j, (y j : ℂ) • complexify (C.layout (Pi.single j (1 : ℝ))).2.2.2.2.2 := by
    rw [hH]
    exact (sepRef_complexify_real_sum (fun j => y j)
      (fun j => (C.layout (Pi.single j (1 : ℝ))).2.2.2.2.2)).symm
  simp only [mixedComplexLayout, Prod.snd_sum, Prod.smul_snd, sepRef_mixedDirection_snd]
  rw [eA, eD, eZ, eH]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    simp [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, complexify]

/-- Real points of the free domain near the reference lie in the central domain of the comparable passage. -/
private theorem sepRef_mem_central {G : MixedTreeCoefficients S} {c₀ : ℝ}
    (hC : (mixedTreeSize G).Compatible C) {A : PrimitiveFlagMap (.mixed S C) D}
    (E₀ : FlagChartExtension D) (Y : MixedChartData A E₀) (ρ : ℝ) (hρ : 0 < ρ)
    (P : MixedComparablePassage G c₀) {t : Space n} {s : Space k}
    (ht : t ∈ Metric.ball b (E₀.restrict ρ hρ).radius) (hs : s ∈ D.freeDomain)
    (hsec : P.threshold < (A.clockExpression 0).eval (Fin.append t s) ∧
      P.slope * Real.log ((A.clockExpression 0).eval (Fin.append t s)) <
        (A.clockExpression 0).eval (Fin.append t s))
    (hH : |(A.clockExpression 1).eval (Fin.append t s) -
        c₀ * (A.clockExpression 0).eval (Fin.append t s)| <
      P.ratioRadius * (A.clockExpression 0).eval (Fin.append t s)) :
    complexify (Fin.append t s) ∈ mixedCentralDomain P (Y.restrict ρ hρ) := by
  classical
  have htE : t ∈ Metric.ball b E₀.radius :=
    Metric.ball_subset_ball (min_le_left _ _) ht
  have htρ : t ∈ Metric.ball b ρ :=
    Metric.ball_subset_ball (le_trans (min_le_right _ _) (half_le_self hρ.le)) ht
  have hT : t ∈ D.ordinaryDomain := E₀.ball_inside (Metric.ball_subset_closedBall htE)
  have hpart := sepRef_parts t s
  have hxD : Fin.append t s ∈ D.domain := sepRef_mem_domain hT hs
  have hreal : Fin.append t s ∈ flagRealDomain (E₀.restrict ρ hρ) D.freeDomain := by
    simp only [flagRealDomain, Set.mem_setOf_eq]
    exact ⟨by rw [hpart.1]; exact ht, by rw [hpart.2]; exact hs⟩
  have hc0 := sepRef_flagComplexClock_real_at (E₀.restrict ρ hρ) (A.clockExpression 0)
    ((Y.restrict ρ hρ).clock 0) hreal
  have hc1 := sepRef_flagComplexClock_real_at (E₀.restrict ρ hρ) (A.clockExpression 1)
    ((Y.restrict ρ hρ).clock 1) hreal
  have hw : complexOrdinaryPart (complexify (Fin.append t s)) = complexify t := by
    funext j
    simp [complexOrdinaryPart, complexify, Fin.append_left]
  set L := (A.clockExpression 0).eval (Fin.append t s) with hLdef
  set W := (A.clockExpression 1).eval (Fin.append t s) with hWdef
  have hL0 : 0 < L := by
    by_contra hneg
    push_neg at hneg
    have h0 : 0 ≤ |W - c₀ * L| := abs_nonneg _
    nlinarith [P.ratioRadius_positive]
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL0.ne'
  have hpt1 : ((Y.restrict ρ hρ).point (complexify (Fin.append t s))).1 = ((L : ℂ), (W : ℂ)) := by
    show (flagComplexClock (E₀.restrict ρ hρ) (A.clockExpression 0) ((Y.restrict ρ hρ).clock 0)
        (complexify (Fin.append t s)),
      flagComplexClock (E₀.restrict ρ hρ) (A.clockExpression 1) ((Y.restrict ρ hρ).clock 1)
        (complexify (Fin.append t s))) = _
    rw [hc0, hc1]
  have hsecC : (L : ℂ) ∈ clockSector P.threshold P.slope := by
    show P.threshold < ((L : ℂ)).re ∧ P.slope * Real.log ‖(L : ℂ)‖ < ((L : ℂ)).re
    rw [Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg hL0.le]
    exact hsec
  have hr1 : ‖(W : ℂ) / (L : ℂ) - (c₀ : ℂ)‖ < P.ratioRadius := by
    have e : (W : ℂ) / (L : ℂ) - (c₀ : ℂ) = (((W - c₀ * L) / L : ℝ) : ℂ) := by
      push_cast
      field_simp
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hL0, div_lt_iff₀ hL0]
    exact hH
  have hr2 : ‖(W : ℂ) - (c₀ : ℂ) * (L : ℂ)‖ < P.ratioRadius * ((L : ℂ)).re := by
    have e : (W : ℂ) - (c₀ : ℂ) * (L : ℂ) = (((W - c₀ * L) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
    exact hH
  have hmem1 : ((Y.restrict ρ hρ).point (complexify (Fin.append t s))).1 ∈
      mixedComparableDomain c₀ P.threshold P.slope P.ratioRadius := by
    rw [hpt1]
    simp only [mixedComparableDomain, Set.mem_setOf_eq]
    exact ⟨hsecC, hr1, (Complex.abs_re_le_norm _).trans_lt hr2⟩
  have hval : (fun j => ((Y.restrict ρ hρ).bounded j).value
      (complexOrdinaryPart (complexify (Fin.append t s)))) = complexify (A.boundedArguments t) := by
    funext j
    rw [hw]
    exact ((Y.restrict ρ hρ).bounded j).real_agreement t ht
  have hbi := A.bounded_identity (Fin.append t s) hxD
  rw [hpart.1] at hbi
  have hcomp : (C.layout (A.boundedArguments t)).2.2 =
      (C.layout (A.arguments (Fin.append t s))).2.2 := by
    rw [← hbi]
    simp [PrimitiveCertificate.withoutClocks]
  have hfields := (C.admitted (A.arguments (Fin.append t s))).mp (A.admitted _ hxD)
  obtain ⟨-, -, -, -, -, -, -, he₀, hd₀, hz₀, hη₀⟩ := hfields
  have he : ‖(C.layout (A.arguments (Fin.append t s))).2.2.1‖ < C.amplitude := he₀
  have hd : ‖(C.layout (A.arguments (Fin.append t s))).2.2.2.1‖ < C.amplitude := hd₀
  have hz : |(C.layout (A.arguments (Fin.append t s))).2.2.2.2.1 - S.stateCenter| <
      C.inputRadius := hz₀
  have hη : ‖(C.layout (A.arguments (Fin.append t s))).2.2.2.2.2 - S.parameterCenter‖ <
      C.parameterSlack := hη₀
  obtain ⟨hCa, hCi, hCp⟩ : C.amplitude ≤ (mixedTreeSize G).amplitude ∧
      C.inputRadius ≤ (mixedTreeSize G).inputRadius ∧
      C.parameterSlack ≤ (mixedTreeSize G).parameterRadius := hC
  have hAmp := (mixedTreeSize G).amplitude_positive
  have hInp := (mixedTreeSize G).input_positive
  have hPar := (mixedTreeSize G).parameter_positive
  have hbox_eq : ((Y.restrict ρ hρ).point (complexify (Fin.append t s))).2 =
      (mixedComplexLayout C (complexify (A.boundedArguments t))).2 := by
    show (mixedComplexLayout C (fun j => ((Y.restrict ρ hρ).bounded j).value
      (complexOrdinaryPart (complexify (Fin.append t s))))).2 = _
    rw [hval]
  have hbox : ((Y.restrict ρ hρ).point (complexify (Fin.append t s))).2 ∈
      mixedCoefficientBox S (5 / 4 * (mixedTreeSize G).amplitude)
        (5 / 4 * (mixedTreeSize G).inputRadius) (5 / 4 * (mixedTreeSize G).parameterRadius) := by
    rw [hbox_eq, sepRef_mixedComplexLayout_snd, hcomp]
    simp only [mixedCoefficientBox, Set.mem_setOf_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [sepRef_complexify_norm]
      linarith
    · rw [sepRef_complexify_norm]
      linarith
    · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      linarith
    · rw [sepRef_complexify_sub, sepRef_complexify_norm]
      linarith
  show complexOrdinaryPart (complexify (Fin.append t s)) ∈ (Y.restrict ρ hρ).ordinaryDomain ∧
    ((Y.restrict ρ hρ).point (complexify (Fin.append t s))).1 ∈
      mixedComparableDomain c₀ P.threshold P.slope P.ratioRadius ∧
    ((Y.restrict ρ hρ).point (complexify (Fin.append t s))).2 ∈
      mixedCoefficientBox S (5 / 4 * (mixedTreeSize G).amplitude)
        (5 / 4 * (mixedTreeSize G).inputRadius) (5 / 4 * (mixedTreeSize G).parameterRadius)
  refine ⟨?_, hmem1, hbox⟩
  rw [MixedChartData.mem_restrict_ordinaryDomain, hw]
  exact ⟨⟨⟨⟨E₀.ball_domain t htE, (Y.clock 0).ball_domain t htE⟩, (Y.clock 1).ball_domain t htE⟩,
    Set.mem_iInter.2 fun j => (Y.bounded j).ball_domain t htE⟩, complexify_mem_ball.mpr htρ⟩

/-- Along a fixed reference free part, the comparability inequalities hold on a neighbourhood. -/
private theorem sepRef_tube {r : ℕ} {P : Fin r → PrimaryCombination D}
    (c0 c1 : ClockExpression D r P) (c₀ M0 δ : ℝ) {s0 : Space k} (hs0 : s0 ∈ D.freeDomain)
    {Kc : Set (Space n)} (hKc : IsCompact Kc) (hK : ∀ t ∈ Kc, t ∈ D.ordinaryDomain)
    (h0 : ∀ t ∈ Kc, M0 < c0.eval (Fin.append t s0) ∧
      |c1.eval (Fin.append t s0) - c₀ * c0.eval (Fin.append t s0)| <
        δ * c0.eval (Fin.append t s0)) :
    ∀ᶠ s in 𝓝 s0, ∀ t ∈ Kc, M0 < c0.eval (Fin.append t s) ∧
      |c1.eval (Fin.append t s) - c₀ * c0.eval (Fin.append t s)| <
        δ * c0.eval (Fin.append t s) := by
  refine hKc.eventually_forall_of_forall_eventually (fun t ht => ?_)
  have hcont0 := sepRef_eval_continuousAt c0 (hK t ht) hs0
  have hcont1 := sepRef_eval_continuousAt c1 (hK t ht) hs0
  have e1 : ∀ᶠ z in 𝓝 (s0, t), M0 < c0.eval (Fin.append z.2 z.1) :=
    ContinuousAt.eventually_lt continuousAt_const hcont0 (h0 t ht).1
  have hHc : ContinuousAt (fun z : Space k × Space n =>
      c1.eval (Fin.append z.2 z.1) - c₀ * c0.eval (Fin.append z.2 z.1)) (s0, t) :=
    hcont1.sub (continuousAt_const.mul hcont0)
  have e2 : ∀ᶠ z in 𝓝 (s0, t), |c1.eval (Fin.append z.2 z.1) - c₀ * c0.eval (Fin.append z.2 z.1)| <
      δ * c0.eval (Fin.append z.2 z.1) :=
    ContinuousAt.eventually_lt (continuous_abs.continuousAt.comp hHc)
      (continuousAt_const.mul hcont0) (h0 t ht).2
  exact e1.and e2

/- Proof sketch. As `mixed_reference_free` (Pending/MixedChartPieces.lean) without proportionality: along the reference inputs
`L → ∞` uniformly on the closed chart ball and the detuning `H = c_H · Z + o_H` has later leading node, so `|H| = o(Re L)` and
`|W/L - c₀| → 0`; the condition is open in the free input. -/
theorem mixed_sep_reference_free {G : MixedTreeCoefficients S} {c₀ : ℝ}
    (hC : (mixedTreeSize G).Compatible C) {A : PrimitiveFlagMap (.mixed S C) D}
    (E₀ : FlagChartExtension D) (Y : MixedChartData A E₀) (ρ : ℝ) (hρ : 0 < ρ) (P : MixedComparablePassage G c₀)
    (hlead : mixedLeadNode A < mixedDetuningNode A c₀) :
    ∀ᶠ q in atTop, (fun j => D.reference q (Fin.natAdd n j)) ∈ mixedFreeDomain P (Y.restrict ρ hρ) := by
  classical
  obtain ⟨hcL_below, hcL_lead⟩ := sepRef_clock_lead A
  have hcH_below : ∀ l, l < mixedLeadNode A → mixedDetuningCoeff A c₀ l = 0 :=
    fun l hl => sepRef_detuning_below A c₀ (lt_trans hl hlead)
  have hcH_lead : mixedDetuningCoeff A c₀ (mixedLeadNode A) = 0 :=
    sepRef_detuning_below A c₀ hlead
  obtain ⟨M0, hM0⟩ := sepRef_sector P.threshold P.slope
  obtain ⟨SB⟩ := FlagSequences.bounded_background_stability D.flag D.flag_saturated
    (FlagSequence.backgroundVariation D.flag)
  set V := FlagSequence.backgroundVariation D.flag with hV
  have hMb : 0 ≤ D.backgroundBound := le_of_lt D.backgroundBound_positive
  have hdiv := SB.divergent D.backgroundBound hMb (mixedLeadNode A)
  have hsep : ∀ l, mixedLeadNode A < l → Tendsto (fun p : ℕ × Space m =>
      V.scale p.1 p.2 l / V.scale p.1 p.2 (mixedLeadNode A))
      (backgroundVariationFilter m D.backgroundBound) (𝓝 0) :=
    fun l hl => SB.separated D.backgroundBound hMb _ l hl
  have hgL := sepRef_ratio_tendsto (F' := backgroundVariationFilter m D.backgroundBound)
    (fun (p : ℕ × Space m) (l : Fin m) => V.scale p.1 p.2 l)
    (fun p l => V.positive p.1 p.2 l) (mixedLeadNode A)
    (clockCoefficients (A.clockExpression 0)) hcL_below hsep
  have hgH := sepRef_ratio_tendsto (F' := backgroundVariationFilter m D.backgroundBound)
    (fun (p : ℕ × Space m) (l : Fin m) => V.scale p.1 p.2 l)
    (fun p l => V.positive p.1 p.2 l) (mixedLeadNode A)
    (mixedDetuningCoeff A c₀) hcH_below hsep
  rw [hcH_lead] at hgH
  have hKc : IsCompact (Metric.closedBall b (E₀.restrict ρ hρ).radius) :=
    isCompact_closedBall _ _
  have hKsub : Metric.closedBall b (E₀.restrict ρ hρ).radius ⊆ D.ordinaryDomain :=
    (E₀.restrict ρ hρ).ball_inside
  obtain ⟨BL, hBL⟩ := sepRef_bound_on_compact hKc
    ((sepRef_clockOrd_contOn (A.clockExpression 0)).mono hKsub)
  obtain ⟨BH, hBH⟩ := sepRef_bound_on_compact hKc
    (((sepRef_clockOrd_contOn (A.clockExpression 1)).sub
      ((continuousOn_const (c := c₀)).mul (sepRef_clockOrd_contOn (A.clockExpression 0)))).mono
        hKsub)
  have hδ : 0 < P.ratioRadius := P.ratioRadius_positive
  have hc : 0 < clockCoefficients (A.clockExpression 0) (mixedLeadNode A) := hcL_lead
  set c := clockCoefficients (A.clockExpression 0) (mixedLeadNode A) with hc_def
  set δ := P.ratioRadius with hδ_def
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = |4 * BL / c| + |4 * (M0 + 1) / c| + |8 * BH / (δ * c)| :=
    ⟨_, rfl⟩
  have hev : ∀ᶠ p in backgroundVariationFilter m D.backgroundBound,
      R ≤ V.scale p.1 p.2 (mixedLeadNode A) ∧
      c / 2 < ∑ l, clockCoefficients (A.clockExpression 0) l *
        (V.scale p.1 p.2 l / V.scale p.1 p.2 (mixedLeadNode A)) ∧
      |∑ l, mixedDetuningCoeff A c₀ l *
        (V.scale p.1 p.2 l / V.scale p.1 p.2 (mixedLeadNode A))| < δ * c / 8 := by
    refine (tendsto_atTop.1 hdiv R).and ((hgL.eventually (lt_mem_nhds (half_lt_self hc))).and ?_)
    filter_upwards [Metric.tendsto_nhds.1 hgH (δ * c / 8)
      (div_pos (mul_pos hδ hc) (by norm_num))] with p hp
    simpa [Real.dist_eq] using hp
  have hev2 := hev
  unfold backgroundVariationFilter at hev2
  obtain ⟨Q, hQ⟩ := Filter.eventually_atTop.1 (Filter.eventually_prod_principal_iff.1 hev2)
  have hbg : ∀ t ∈ Metric.closedBall b (E₀.restrict ρ hρ).radius, ∀ i : Fin m,
      |D.background t i| ≤ D.backgroundBound := by
    intro t ht i
    have h1 := D.background_bounded t (hKsub ht)
    calc |D.background t i| = ‖D.background t i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖D.background t‖ := norm_le_pi_norm _ _
      _ ≤ D.backgroundBound := h1
  have href : ∀ q, Q ≤ q → ∀ t ∈ Metric.closedBall b (E₀.restrict ρ hρ).radius,
      M0 + 1 ≤ (A.clockExpression 0).eval (Fin.append t (sepRefFree D q)) ∧
      |(A.clockExpression 1).eval (Fin.append t (sepRefFree D q)) -
          c₀ * (A.clockExpression 0).eval (Fin.append t (sepRefFree D q))| <
        δ * (A.clockExpression 0).eval (Fin.append t (sepRefFree D q)) := by
    intro q hq t ht
    have hT : t ∈ D.ordinaryDomain := hKsub ht
    have hs : sepRefFree D q ∈ D.freeDomain := D.reference_free q
    have hZ := sepRef_variation_scale D q hT
    have hZl : ∀ l, V.scale q (D.background t) l = D.scale (Fin.append t (sepRefFree D q)) l :=
      fun l => congrFun hZ l
    obtain ⟨h1, h2, h3⟩ := hQ q hq (D.background t) (hbg t ht)
    dsimp only at h1 h2 h3
    simp only [hZl] at h1 h2 h3
    have hZpos : 0 < D.scale (Fin.append t (sepRefFree D q)) (mixedLeadNode A) :=
      D.positive t hT _ hs _
    have hZne := hZpos.ne'
    have hsplitL := sepRef_eval_split (A.clockExpression 0) (sepRefFree D q)
      (i0 := mixedLeadNode A) hZne
    have hsplitW := sepRef_eval_split (A.clockExpression 1) (sepRefFree D q)
      (i0 := mixedLeadNode A) hZne
    have hkey : ∑ l, mixedDetuningCoeff A c₀ l *
        (D.scale (Fin.append t (sepRefFree D q)) l /
          D.scale (Fin.append t (sepRefFree D q)) (mixedLeadNode A)) =
        ∑ l, clockCoefficients (A.clockExpression 1) l *
          (D.scale (Fin.append t (sepRefFree D q)) l /
            D.scale (Fin.append t (sepRefFree D q)) (mixedLeadNode A)) -
        c₀ * ∑ l, clockCoefficients (A.clockExpression 0) l *
          (D.scale (Fin.append t (sepRefFree D q)) l /
            D.scale (Fin.append t (sepRefFree D q)) (mixedLeadNode A)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro l _
      simp only [mixedDetuningCoeff, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hHval : (A.clockExpression 1).eval (Fin.append t (sepRefFree D q)) -
        c₀ * (A.clockExpression 0).eval (Fin.append t (sepRefFree D q)) =
        D.scale (Fin.append t (sepRefFree D q)) (mixedLeadNode A) *
          (∑ l, mixedDetuningCoeff A c₀ l *
            (D.scale (Fin.append t (sepRefFree D q)) l /
              D.scale (Fin.append t (sepRefFree D q)) (mixedLeadNode A))) +
        (clockOrdinaryPart (A.clockExpression 1) t - c₀ * clockOrdinaryPart (A.clockExpression 0) t) := by
      rw [hsplitW, hsplitL, hkey]
      ring
    have hR1 : 4 * BL / c ≤ D.scale (Fin.append t (sepRefFree D q)) (mixedLeadNode A) := by
      have := le_abs_self (4 * BL / c)
      have := abs_nonneg (4 * (M0 + 1) / c)
      have := abs_nonneg (8 * BH / (δ * c))
      linarith
    have hR2 : 4 * (M0 + 1) / c ≤ D.scale (Fin.append t (sepRefFree D q)) (mixedLeadNode A) := by
      have := le_abs_self (4 * (M0 + 1) / c)
      have := abs_nonneg (4 * BL / c)
      have := abs_nonneg (8 * BH / (δ * c))
      linarith
    have hR3 : 8 * BH / (δ * c) ≤ D.scale (Fin.append t (sepRefFree D q)) (mixedLeadNode A) := by
      have := le_abs_self (8 * BH / (δ * c))
      have := abs_nonneg (4 * BL / c)
      have := abs_nonneg (4 * (M0 + 1) / c)
      linarith
    have hb := sepRef_real_bounds (Z := D.scale (Fin.append t (sepRefFree D q)) (mixedLeadNode A))
      (gL := ∑ l, clockCoefficients (A.clockExpression 0) l *
        (D.scale (Fin.append t (sepRefFree D q)) l /
          D.scale (Fin.append t (sepRefFree D q)) (mixedLeadNode A)))
      (gH := ∑ l, mixedDetuningCoeff A c₀ l *
        (D.scale (Fin.append t (sepRefFree D q)) l /
          D.scale (Fin.append t (sepRefFree D q)) (mixedLeadNode A)))
      (oL := clockOrdinaryPart (A.clockExpression 0) t)
      (oH := clockOrdinaryPart (A.clockExpression 1) t - c₀ * clockOrdinaryPart (A.clockExpression 0) t)
      (c := c) (δ := δ) (M1 := M0 + 1) (BL := BL) (BH := BH)
      hZpos hc hδ h2 h3 (hBL t ht) (hBH t ht)
      ((div_le_iff₀ hc).1 hR1) ((div_le_iff₀ hc).1 hR2) ((div_le_iff₀ (mul_pos hδ hc)).1 hR3)
    rw [hHval, hsplitL]
    exact hb
  have htube : ∀ q, Q ≤ q → ∀ᶠ s in 𝓝 (sepRefFree D q), ∀ t ∈ Metric.closedBall b (E₀.restrict ρ hρ).radius,
      M0 < (A.clockExpression 0).eval (Fin.append t s) ∧
      |(A.clockExpression 1).eval (Fin.append t s) -
          c₀ * (A.clockExpression 0).eval (Fin.append t s)| <
        δ * (A.clockExpression 0).eval (Fin.append t s) := fun q hq =>
    sepRef_tube (A.clockExpression 0) (A.clockExpression 1) c₀ M0 δ (s0 := sepRefFree D q)
      (D.reference_free q) hKc
      (fun t ht => hKsub ht)
      (fun t ht => ⟨by linarith [(href q hq t ht).1], (href q hq t ht).2⟩)
  have hfinal : ∀ q, Q ≤ q → sepRefFree D q ∈ mixedFreeDomain P (Y.restrict ρ hρ) := by
    intro q hq
    unfold mixedFreeDomain
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [htube q hq, D.free_open.mem_nhds (D.reference_free q)] with s hs1 hs2
    show s ∈ D.freeDomain ∧ ∀ t ∈ Metric.ball b (E₀.restrict ρ hρ).radius,
      complexify (Fin.append t s) ∈ mixedCentralDomain P (Y.restrict ρ hρ)
    refine ⟨hs2, fun t ht => ?_⟩
    obtain ⟨h1, h2⟩ := hs1 t (Metric.ball_subset_closedBall ht)
    exact sepRef_mem_central hC E₀ Y ρ hρ P ht hs2 (hM0 _ h1.le) h2
  exact Filter.eventually_atTop.2 ⟨Q, fun q hq => hfinal q hq⟩

end Hilbert16.MixedLayers
