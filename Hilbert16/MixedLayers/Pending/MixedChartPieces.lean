import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible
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
import Hilbert16.MixedLayers.ComparableDispersal
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.PassageExistence
import Hilbert16.MixedLayers.Pending.RegimeFacts
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagSum
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerChartDataExists
/-!
# Pieces of a comparable chart choice
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S} {E : FlagChartExtension D}

/-- A finite leading index of a coefficient vector: the node itself is nonzero, earlier nodes vanish,
and the leading value is the coefficient there. -/
private lemma mixedLead_spec {c : Space m} {ℓ : Fin m} (h : leadIndex c = (ℓ : WithTop (Fin m))) :
    c ℓ ≠ 0 ∧ (∀ j, j < ℓ → c j = 0) ∧ leadValue c = c ℓ := by
  refine ⟨?_, fun j hj => ?_, ?_⟩
  · unfold leadIndex at h
    have hmem' := Finset.mem_of_min h
    simpa using hmem'
  · by_contra hne
    have hle : leadIndex c ≤ (j : WithTop (Fin m)) := by
      unfold leadIndex
      apply Finset.min_le
      simp [hne]
    rw [h] at hle
    exact (not_le_of_gt hj) (WithTop.coe_le_coe.mp hle)
  · unfold leadValue
    rw [h]
    rfl

/-- A coefficient vector with a positive leading entry has leading index at that entry. -/
private lemma mixedLead_of_positive {c : Space m} (h : ∃ i, 0 < c i ∧ ∀ j, j < i → c j = 0) :
    ∃ ℓ : Fin m, leadIndex c = (ℓ : WithTop (Fin m)) ∧ 0 < leadValue c := by
  obtain ⟨i, hpos, hbefore⟩ := h
  have hidx : leadIndex c = (i : WithTop (Fin m)) := by
    apply le_antisymm
    · unfold leadIndex
      apply Finset.min_le
      simp [hpos.ne']
    · unfold leadIndex
      apply Finset.le_min
      intro j hj
      have hjne : c j ≠ 0 := (Finset.mem_filter.mp hj).2
      have hnot : ¬ j < i := fun hji => hjne (hbefore j hji)
      exact WithTop.coe_le_coe.mpr (le_of_not_gt hnot)
  refine ⟨i, hidx, ?_⟩
  unfold leadValue
  rw [hidx]
  exact hpos

/-- The leading value of a vector with positive leading entry is positive. -/
private lemma mixedLead_value_pos {c : Space m} {ℓ : Fin m}
    (hc : ∃ i, 0 < c i ∧ ∀ j, j < i → c j = 0) (h : leadIndex c = (ℓ : WithTop (Fin m))) :
    0 < leadValue c := by
  obtain ⟨hne, hbefore, hval⟩ := mixedLead_spec h
  obtain ⟨i, hpos, hbi⟩ := hc
  rw [hval]
  rcases lt_trichotomy i ℓ with hlt | heq | hgt
  · exact absurd (hbefore i hlt) hpos.ne'
  · rw [← heq]
    exact hpos
  · exact absurd (hbi ℓ hgt) hne

/-- A primary clock expression is a `primary` constructor. -/
private lemma mixedClock_primary_exists {r : ℕ} {primary : Fin r → PrimaryCombination D}
    {e : ClockExpression D r primary} (h : e.IsPrimary) : ∃ i, e = .primary i := by
  cases e with
  | primary i => exact ⟨i, rfl⟩
  | ordinary v => exact False.elim h

/-- A primary combination with leading node `ℓ` has `P.eval (reference q) / scale q ℓ → P.coefficient ℓ`. -/
private lemma mixedPrimary_leading_tendsto (P : PrimaryCombination D) (ℓ : Fin m)
    (hbefore : ∀ j, j < ℓ → P.coefficient j = 0) :
    Tendsto (fun q => P.eval (D.reference q) / D.flag.scale q ℓ) atTop (nhds (P.coefficient ℓ)) := by
  have hscale : ∀ q i, D.scale (D.reference q) i = D.flag.scale q i := fun q i =>
    (congrFun (D.reference_scale q) i).symm
  have hsum : ∀ q, P.eval (D.reference q) / D.flag.scale q ℓ =
      ∑ i, P.coefficient i * (D.flag.scale q i / D.flag.scale q ℓ) +
        P.ordinary.value (fun j => D.reference q (Fin.castAdd k j)) / D.flag.scale q ℓ := by
    intro q
    simp only [PrimaryCombination.eval, hscale, add_div, Finset.sum_div, mul_div_assoc]
  have hterm : ∀ i, Tendsto (fun q => P.coefficient i * (D.flag.scale q i / D.flag.scale q ℓ)) atTop
      (nhds (if i = ℓ then P.coefficient ℓ else 0)) := by
    intro i
    rcases lt_trichotomy ℓ i with hlt | heq | hgt
    · have h := (D.flag.hierarchy ℓ i hlt).const_mul (P.coefficient i)
      rw [mul_zero] at h
      simp only [hlt.ne', ↓reduceIte]
      exact h
    · subst heq
      simp only [↓reduceIte]
      refine Tendsto.congr (fun q => ?_) tendsto_const_nhds
      rw [div_self (D.flag.positive q ℓ).ne', mul_one]
    · simp only [hgt.ne, ↓reduceIte, hbefore i hgt, zero_mul]
      exact tendsto_const_nhds
  have hsumTend := tendsto_finsetSum Finset.univ (fun i _ => hterm i)
  have hsumVal : (∑ i, if i = ℓ then P.coefficient ℓ else (0 : ℝ)) = P.coefficient ℓ := by
    simp
  have hord : Tendsto (fun q => P.ordinary.value (fun j => D.reference q (Fin.castAdd k j)) /
      D.flag.scale q ℓ) atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun q => P.ordinary.bound / D.flag.scale q ℓ)
      (Filter.Eventually.of_forall fun q => ?_) ?_
    · rw [Real.norm_eq_abs, abs_div, abs_of_pos (D.flag.positive q ℓ)]
      exact div_le_div_of_nonneg_right (P.ordinary.bounded _ (D.reference_ordinary q))
        (D.flag.positive q ℓ).le
    · exact Tendsto.div_atTop tendsto_const_nhds (D.flag.diverges ℓ)
  have htot := hsumTend.add hord
  rw [hsumVal, add_zero] at htot
  exact Tendsto.congr (fun q => (hsum q).symm) htot

/-- The clock of a primary expression, divided by the flag scale of its leading node, converges to the
leading coefficient. -/
private lemma mixedClock_leading_tendsto {A : PrimitiveFlagMap (.mixed S C) D} (j : Fin 2) (ℓ : Fin m)
    (hprim : (A.clockExpression j).IsPrimary)
    (hbefore : ∀ i, i < ℓ → clockCoefficient (A.clockExpression j) i = 0) :
    Tendsto (fun q => (PrimitiveCertificate.mixed S C).clock j (A.arguments (D.reference q)) /
      D.flag.scale q ℓ) atTop (nhds (clockCoefficient (A.clockExpression j) ℓ)) := by
  obtain ⟨r, hr⟩ := mixedClock_primary_exists hprim
  have hclock : ∀ q, (PrimitiveCertificate.mixed S C).clock j (A.arguments (D.reference q)) =
      (A.primary r).eval (D.reference q) := by
    intro q
    have hx : D.reference q ∈ D.domain := ⟨D.reference_ordinary q, D.reference_free q⟩
    rw [A.clock_identity (D.reference q) hx j, hr]
    rfl
  have hcoef : clockCoefficient (A.clockExpression j) = (A.primary r).coefficient := by
    rw [hr]
    rfl
  have hfun : (fun q => (PrimitiveCertificate.mixed S C).clock j (A.arguments (D.reference q)) /
      D.flag.scale q ℓ) = (fun q => (A.primary r).eval (D.reference q) / D.flag.scale q ℓ) :=
    funext fun q => by rw [hclock q]
  have hb : ∀ i, i < ℓ → (A.primary r).coefficient i = 0 := fun i hi => by
    rw [← hcoef]
    exact hbefore i hi
  rw [hfun, hcoef]
  exact mixedPrimary_leading_tendsto (A.primary r) ℓ hb

/-- In the undamped comparable regime the ratio of the leading coefficients is the limiting slope, and it is
positive. -/
private lemma mixedRegime_ratio_slopeLimit {reg : MixedRegime} (hreg : reg.order = .eq)
    {A : PrimitiveFlagMap (.mixed S C) D} (hA : mixedRegime A = reg) (hfalse : S.damped = false) :
    reg.ratio = S.slopeLimit ∧ 0 < reg.ratio := by
  have hp0 : (A.clockExpression 0).IsPrimary := A.large_clock_regime.1
  have hp1 : (A.clockExpression 1).IsPrimary := A.large_clock_regime.2.1
  obtain ⟨r0, hr0⟩ := mixedClock_primary_exists hp0
  obtain ⟨r1, hr1⟩ := mixedClock_primary_exists hp1
  have hpos0 : ∃ i, 0 < clockCoefficient (A.clockExpression 0) i ∧
      ∀ j, j < i → clockCoefficient (A.clockExpression 0) j = 0 := by
    rw [hr0]
    exact (A.primary r0).positive_leading
  have hpos1 : ∃ i, 0 < clockCoefficient (A.clockExpression 1) i ∧
      ∀ j, j < i → clockCoefficient (A.clockExpression 1) j = 0 := by
    rw [hr1]
    exact (A.primary r1).positive_leading
  obtain ⟨ℓ, hidx0, hvalpos0⟩ := mixedLead_of_positive hpos0
  have hidx1 : leadIndex (clockCoefficient (A.clockExpression 1)) = (ℓ : WithTop (Fin m)) := by
    have horder : compare (leadIndex (clockCoefficient (A.clockExpression 0)))
        (leadIndex (clockCoefficient (A.clockExpression 1))) = .eq := by
      have hfields := congrArg MixedRegime.order hA
      have h := hfields.trans hreg
      simpa [mixedRegime] using h
    rw [← compare_eq_iff_eq.mp horder, hidx0]
  obtain ⟨hne0, hbef0, hval0⟩ := mixedLead_spec hidx0
  obtain ⟨hne1, hbef1, hval1⟩ := mixedLead_spec hidx1
  have hvalpos1 : 0 < leadValue (clockCoefficient (A.clockExpression 1)) :=
    mixedLead_value_pos hpos1 hidx1
  have hc0pos : 0 < clockCoefficient (A.clockExpression 0) ℓ := by
    rw [← hval0]
    exact hvalpos0
  have hc1pos : 0 < clockCoefficient (A.clockExpression 1) ℓ := by
    rw [← hval1]
    exact hvalpos1
  have hL0 := mixedClock_leading_tendsto (A := A) 0 ℓ hp0 hbef0
  have hL1 := mixedClock_leading_tendsto (A := A) 1 ℓ hp1 hbef1
  have hratioLimit : Tendsto (fun q => (PrimitiveCertificate.mixed S C).clock 1 (A.arguments (D.reference q)) /
      (PrimitiveCertificate.mixed S C).clock 0 (A.arguments (D.reference q))) atTop
      (nhds (clockCoefficient (A.clockExpression 1) ℓ / clockCoefficient (A.clockExpression 0) ℓ)) := by
    have hdiv := hL1.div hL0 hne0
    refine Tendsto.congr (fun q => ?_) hdiv
    exact div_div_div_cancel_right₀ (D.flag.positive q ℓ).ne' _ _
  have hlargeLimit := A.large_clock_regime.2.2.2.2.1 hfalse
  have hslope : S.slopeLimit = clockCoefficient (A.clockExpression 1) ℓ /
      clockCoefficient (A.clockExpression 0) ℓ :=
    tendsto_nhds_unique hlargeLimit hratioLimit
  have hregRatio : reg.ratio = clockCoefficient (A.clockExpression 1) ℓ /
      clockCoefficient (A.clockExpression 0) ℓ := by
    subst hA
    have hdef : (mixedRegime A).ratio = leadValue (clockCoefficient (A.clockExpression 1)) /
        leadValue (clockCoefficient (A.clockExpression 0)) := rfl
    rw [hdef, hval1, hval0]
  refine ⟨hregRatio.trans hslope.symm, ?_⟩
  rw [hregRatio]
  exact div_pos hc1pos hc0pos

/-- With proportional clock coefficients, the complex detuning `W - c₀ L` at any complex point is the
difference of the ordinary parts of the two clocks. -/
private lemma mixedDetuning_complex {A : PrimitiveFlagMap (.mixed S C) D} {E : FlagChartExtension D}
    (Y : MixedChartData A E) {c₀ : ℝ}
    (hprop : clockCoefficients (A.clockExpression 1) = c₀ • clockCoefficients (A.clockExpression 0))
    (x : ComplexSpace (n + k)) :
    flagComplexClock E (A.clockExpression 1) (Y.clock 1) x -
        (c₀ : ℂ) * flagComplexClock E (A.clockExpression 0) (Y.clock 0) x =
      (Y.clock 1).value (complexOrdinaryPart x) - (c₀ : ℂ) * (Y.clock 0).value (complexOrdinaryPart x) := by
  have hcoef : ∀ l, clockCoefficients (A.clockExpression 1) l =
      c₀ * clockCoefficients (A.clockExpression 0) l := by
    intro l
    have h := congrFun hprop l
    simpa [Pi.smul_apply, smul_eq_mul] using h
  have hsum : ∑ l, ((clockCoefficients (A.clockExpression 1) l : ℝ) : ℂ) * flagScales E x l =
      (c₀ : ℂ) * ∑ l, ((clockCoefficients (A.clockExpression 0) l : ℝ) : ℂ) * flagScales E x l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hcoef l]
    push_cast
    ring
  unfold flagComplexClock
  rw [hsum]
  ring

/- Proof sketch. Comparable regime (`hreg`): the leading nodes of the clocks coincide and `reg.ratio > 0`
(`mixedRegime_ratio_pos`). Damped (`S.damped = true`): `S.damped_rates` gives zero slopes and positive intercepts, so
`rate c j = intercept j > 0` for every `c`. Undamped: the flag map's `large_clock_regime` gives `W / L → S.slopeLimit` along
the flag (clocks primary with coefficient vectors `c_W`, `c_L`, both leading at the same node, the scales of later nodes being
negligible: `FlagSequence.hierarchy`), so the leading ratio `reg.ratio = leadValue c_W / leadValue c_L` (`mixedRegime`) equals
`S.slopeLimit`; it is positive, so `S.positive_limit_rates` applies. -/
/-- The limiting rates of a comparable substitution are positive at its ratio. -/
theorem mixedRegime_rates_pos {reg : MixedRegime} (hreg : reg.order = .eq) {A : PrimitiveFlagMap (.mixed S C) D}
    (hA : mixedRegime A = reg) :
    (∀ j, 0 < S.left.rate reg.ratio j) ∧ ∀ j, 0 < S.right.rate reg.ratio j := by
  by_cases hd : S.damped = true
  · rcases S.damped_rates hd with ⟨hleft, hright⟩
    constructor
    · intro j
      rcases hleft j with ⟨hslope, hintercept, _⟩
      have hpos : 0 < (S.left.intercept j : ℝ) := by exact_mod_cast hintercept
      simpa [MixedRateList.rate, hslope] using hpos
    · intro j
      rcases hright j with ⟨hslope, hintercept, _⟩
      have hpos : 0 < (S.right.intercept j : ℝ) := by exact_mod_cast hintercept
      simpa [MixedRateList.rate, hslope] using hpos
  · have hfalse : S.damped = false := by simpa using hd
    obtain ⟨hratio, hpos⟩ := mixedRegime_ratio_slopeLimit hreg hA hfalse
    have hsl : 0 < S.slopeLimit := by rwa [hratio] at hpos
    rw [hratio]
    exact S.positive_limit_rates hfalse hsl

/- Proof sketch. Damped: `S.damped_rates` gives zero slopes, so the rates do not depend on the ratio and
`S.fast_rates` at `S.slopeLimit` gives the bound. Undamped: the ratio is `S.slopeLimit` (as in `mixedRegime_rates_pos`), and
`S.fast_rates` applies directly. -/
/-- The fast rates of a comparable substitution are at least the fast lower rate at its ratio. -/
theorem mixedRegime_fast_rates {reg : MixedRegime} (hreg : reg.order = .eq) {A : PrimitiveFlagMap (.mixed S C) D}
    (hA : mixedRegime A = reg) :
    (∀ j ∈ S.left.fast, S.fastLower ≤ S.left.rate reg.ratio j) ∧
      ∀ j ∈ S.right.fast, S.fastLower ≤ S.right.rate reg.ratio j := by
  by_cases hd : S.damped = true
  · rcases S.damped_rates hd with ⟨hleft, hright⟩
    constructor
    · intro j hj
      have h := S.fast_rates.1 j hj
      rcases hleft j with ⟨hslope, _, _⟩
      simpa [MixedRateList.rate, hslope] using h
    · intro j hj
      have h := S.fast_rates.2 j hj
      rcases hright j with ⟨hslope, _, _⟩
      simpa [MixedRateList.rate, hslope] using h
  · have hfalse : S.damped = false := by simpa using hd
    obtain ⟨hratio, _⟩ := mixedRegime_ratio_slopeLimit hreg hA hfalse
    rw [hratio]
    exact S.fast_rates

/-- A solution of the triangular scale system is reached from zero after `m` steps: a dependent node
uses only strictly later nodes, so the iteration fixes the nodes from the last one backwards. -/
private lemma flagScaleVector_eq_of_solution {m k : ℕ} {F : FlagSignature m k} (B : ComplexSpace m)
    (X : ComplexSpace k) (Z : Fin m → ℂ)
    (hfree : ∀ l, Z (F.freeNode l) = X l)
    (hdep : ∀ i, i ∉ Set.range F.freeNode →
      Z i = Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z j + B i)) :
    flagScaleVector F B X = Z := by
  have hstepFree : ∀ (v : Fin m → ℂ) (i : Fin m) (h : i ∈ Set.range F.freeNode),
      flagScaleStep F B X v i = X (Classical.choose h) := by
    intro v i h
    unfold flagScaleStep
    rw [dif_pos h]
  have hstepDep : ∀ (v : Fin m → ℂ) (i : Fin m), i ∉ Set.range F.freeNode →
      flagScaleStep F B X v i = Complex.exp (∑ j, (F.coefficient i j : ℂ) * v j + B i) := by
    intro v i h
    unfold flagScaleStep
    rw [dif_neg h]
  have key : ∀ r : ℕ, ∀ i : Fin m, m - r ≤ i.val →
      (flagScaleStep F B X)^[r] 0 i = Z i := by
    intro r
    induction r with
    | zero =>
      intro i hi
      exact absurd hi (by have := i.isLt; omega)
    | succ r ih =>
      intro i hi
      rw [Function.iterate_succ_apply']
      by_cases h : i ∈ Set.range F.freeNode
      · rw [hstepFree _ i h]
        have hc : F.freeNode (Classical.choose h) = i := Classical.choose_spec h
        exact (hfree _).symm.trans (congrArg Z hc)
      · rw [hstepDep _ i h, hdep i h]
        congr 2
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i < j
        · rw [ih j (by have := j.isLt; have := hij; simp only [Fin.lt_def] at hij; omega)]
        · rw [F.triangular i j (le_of_not_gt hij)]
          simp
  funext i
  exact key m i (by rw [Nat.sub_self]; exact Nat.zero_le _)

/-- At a real independent point whose ordinary part lies in the chart ball, the complex flag scales are
the real flag scales. -/
private lemma flagScales_real {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} (E : FlagChartExtension D)
    {t : Space n} (ht : t ∈ Metric.ball b E.radius) {s : Space k} (hs : s ∈ D.freeDomain) :
    flagScales E (complexify (Fin.append t s)) = fun i => ((D.scale (Fin.append t s) i : ℝ) : ℂ) := by
  have ht' : t ∈ D.ordinaryDomain := E.ball_inside (Metric.ball_subset_closedBall ht)
  have hord : complexOrdinaryPart (complexify (Fin.append t s)) = complexify t := by
    funext j
    simp [complexOrdinaryPart, complexify, Fin.append_left]
  have hfreePart : complexFreePart (complexify (Fin.append t s)) = fun l => (s l : ℂ) := by
    funext l
    simp [complexFreePart, complexify, Fin.append_right]
  unfold flagScales
  rw [hord, hfreePart]
  have hB : E.background (complexify t) = fun i => (D.background t i : ℂ) := by
    funext i
    exact E.real_agreement t ht i
  rw [hB]
  apply flagScaleVector_eq_of_solution
  · intro l
    simp only [D.free_identity t ht' s hs]
  · intro i hi
    have hlog := D.dependency t ht' s hs i hi
    have hexp : D.scale (Fin.append t s) i =
        Real.exp (∑ j, F.coefficient i j * D.scale (Fin.append t s) j + D.background t i) := by
      rw [← hlog, Real.exp_log (D.positive t ht' s hs i)]
    rw [hexp, Complex.ofReal_exp]
    congr 1
    push_cast
    rfl

/-- The ordinary part of the complexified concatenation is the complexified ordinary part. -/
private lemma complexOrdinaryPart_complexify_append {n k : ℕ} (t : Space n) (s : Space k) :
    complexOrdinaryPart (complexify (Fin.append t s)) = complexify t := by
  funext j
  simp [complexOrdinaryPart, complexify, Fin.append_left]

/-- At a real independent point over the chart ball, a complex clock is the real clock. -/
private lemma flagComplexClock_real {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} (E : FlagChartExtension D) {r : ℕ}
    {primary : Fin r → PrimaryCombination D} (c : ClockExpression D r primary)
    (o : FlagOrdinaryExtension E (clockOrdinaryPart c))
    {t : Space n} (ht : t ∈ Metric.ball b E.radius) {s : Space k} (hs : s ∈ D.freeDomain) :
    flagComplexClock E c o (complexify (Fin.append t s)) =
      ((∑ l, clockCoefficients c l * D.scale (Fin.append t s) l + clockOrdinaryPart c t : ℝ) : ℂ) := by
  unfold flagComplexClock
  rw [complexOrdinaryPart_complexify_append, flagScales_real E ht hs, o.real_agreement t ht]
  push_cast
  rfl

/-- The norm of a complexified real vector is at most the norm of the vector. -/
private lemma norm_complexify_le' {a : ℕ} (x : Space a) : ‖complexify x‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun j => ?_
  simp only [complexify, Complex.norm_real]
  exact norm_le_pi_norm x j

/-- The complexified layout of a complexified real argument, as a direction. -/
private lemma mixedComplexLayout_complexify_point {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    (C : MixedCertificate K S) (y : Space a) :
    mixedComplexLayout C (complexify y) = mixedDirection (C.layout y) := by
  classical
  have hdecomp : y = ∑ j : Fin a, y j • (Pi.single j 1 : Space a) := by
    simpa only [← Pi.single_smul', smul_eq_mul, mul_one] using
      (Finset.univ_sum_single y).symm
  have hlayout : C.layout y = ∑ j : Fin a, y j • C.layout (Pi.single j 1) := by
    conv_lhs => rw [hdecomp]
    simp only [map_sum, map_smul]
  ext <;>
    simp only [mixedComplexLayout, mixedDirection, complexify, hlayout, Finset.sum_apply,
      Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, Complex.real_smul,
      Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul]

/-- A real coefficient point whose components lie in the admitted box lies in the `5/4` coefficient box of a
compatible library. -/
private lemma mixedDirection_mem_coefficientBox {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    {C : MixedCertificate K S} {B : MixedLibraryBounds S} (hB : B.Compatible C) {v : Space a}
    {L W : ℝ} {e : Space S.left.count} {d : Space S.right.count} {z : ℝ}
    {η : Space S.ordinaryDimension}
    (hv : C.layout v = (L, W, e, d, z, η))
    (he : ‖e‖ < C.amplitude) (hd : ‖d‖ < C.amplitude) (hz : |z - S.stateCenter| < C.inputRadius)
    (hη : ‖η - S.parameterCenter‖ < C.parameterSlack) :
    (mixedDirection (C.layout v)).2 ∈
      mixedCoefficientBox S (5 / 4 * B.amplitude) (5 / 4 * B.inputRadius) (5 / 4 * B.parameterRadius) := by
  obtain ⟨hA, hI, hP⟩ := hB
  have hAp := B.amplitude_positive
  have hIp := B.input_positive
  have hPp := B.parameter_positive
  rw [hv]
  have hηeq : complexify η - complexify S.parameterCenter = complexify (η - S.parameterCenter) := by
    funext j
    simp [complexify]
  have hzeq : ((z : ℂ) - (S.stateCenter : ℂ)) = ((z - S.stateCenter : ℝ) : ℂ) :=
    (Complex.ofReal_sub _ _).symm
  simp only [mixedCoefficientBox, mixedDirection, Set.mem_setOf_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact lt_of_le_of_lt (norm_complexify_le' e) (by linarith)
  · exact lt_of_le_of_lt (norm_complexify_le' d) (by linarith)
  · rw [hzeq, Complex.norm_real, Real.norm_eq_abs]
    linarith
  · rw [hηeq]
    exact lt_of_le_of_lt (norm_complexify_le' _) (by linarith)

/-- Along a saturated flag, a clock with leading index `ℓ` and positive leading coefficient diverges, uniformly on
every fixed background box. -/
private lemma flag_clock_tendsto {m k : ℕ} {F : FlagSignature m k} (A : FlagSequence F)
    (hA : Saturated A) (V : RealBackgroundVariation A) (M : ℝ) (hM : 0 ≤ M) (c : Fin m → ℝ)
    (ℓ : Fin m) (hℓ : 0 < c ℓ) (hbefore : ∀ j, j < ℓ → c j = 0) :
    Tendsto (fun p : ℕ × Space m => ∑ l, c l * V.scale p.1 p.2 l)
      (backgroundVariationFilter m M) atTop := by
  have hZ := (FlagSequences.background_uniform_hierarchy A V hA M hM ℓ).1
  have hR := fun j (hj : ℓ < j) => (FlagSequences.background_uniform_hierarchy A V hA M hM ℓ).2 j hj
  have hterm : ∀ l : Fin m, Tendsto (fun p : ℕ × Space m => c l * (V.scale p.1 p.2 l / V.scale p.1 p.2 ℓ))
      (backgroundVariationFilter m M) (nhds (if l = ℓ then c ℓ else 0)) := by
    intro l
    rcases lt_trichotomy l ℓ with hlt | heq | hgt
    · have hc := hbefore l hlt
      have hfun : (fun p : ℕ × Space m => c l * (V.scale p.1 p.2 l / V.scale p.1 p.2 ℓ)) = fun _ => 0 :=
        funext fun p => by rw [hc, zero_mul]
      rw [hfun, if_neg hlt.ne]
      exact tendsto_const_nhds
    · subst heq
      have hfun : (fun p : ℕ × Space m => c l * (V.scale p.1 p.2 l / V.scale p.1 p.2 l)) = fun _ => c l :=
        funext fun p => by rw [div_self (V.positive p.1 p.2 l).ne', mul_one]
      rw [hfun, if_pos rfl]
      exact tendsto_const_nhds
    · have h := (hR l hgt).const_mul (c l)
      rw [mul_zero] at h
      rw [if_neg hgt.ne']
      exact h
  have hG : Tendsto (fun p : ℕ × Space m => ∑ l, c l * (V.scale p.1 p.2 l / V.scale p.1 p.2 ℓ))
      (backgroundVariationFilter m M) (nhds (c ℓ)) := by
    have h := tendsto_finsetSum Finset.univ (fun l _ => hterm l)
    have hval : ∑ l : Fin m, (if l = ℓ then c ℓ else 0) = c ℓ := by simp
    rw [hval] at h
    exact h
  have hprod := Filter.Tendsto.pos_mul_atTop hℓ hG hZ
  refine Filter.Tendsto.congr (fun p => ?_) hprod
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_assoc, div_mul_cancel₀ _ (V.positive p.1 p.2 ℓ).ne']

/-- At a point of the reference sequence, the real dependent scales are the reevaluated scales with the actual
background; hence the reference clock diverges uniformly in the ordinary point of the chart. -/
private lemma reference_scale_eq_variation {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
    (D : RealFlagCoordinates F n b) (q : ℕ) {t : Space n} (ht : t ∈ D.ordinaryDomain) :
    D.scale (Fin.append t (fun j => D.reference q (Fin.natAdd n j))) =
      D.flag.backgroundVariation.scale q (D.background t) := by
  have hfree : (fun j => D.reference q (Fin.natAdd n j)) ∈ D.freeDomain := D.reference_free q
  have hsplit : Fin.append (fun j => D.reference q (Fin.castAdd k j))
      (fun j => D.reference q (Fin.natAdd n j)) = D.reference q := Fin.append_castAdd_natAdd
  have hfreeId := D.free_identity (fun j => D.reference q (Fin.castAdd k j)) (D.reference_ordinary q)
    (fun j => D.reference q (Fin.natAdd n j)) hfree
  rw [hsplit] at hfreeId
  refine RealBackgroundVariation.unique_scales D.flag.backgroundVariation q (D.background t) _
    (fun i => D.positive t ht _ hfree i) (fun l => ?_) (fun i hi => D.dependency t ht _ hfree i hi)
  rw [D.free_identity t ht _ hfree l, D.reference_scale q, hfreeId l]

/-- Along the reference sequence, the reference clock exceeds any fixed level, eventually in the sequence index and
uniformly over all ordinary points of the chart. -/
private lemma reference_clock_eventually {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
    (D : RealFlagCoordinates F n b) (c : Fin m → ℝ) (ℓ : Fin m) (hℓ : 0 < c ℓ)
    (hbefore : ∀ j, j < ℓ → c j = 0) (Λ : ℝ) :
    ∀ᶠ q in atTop, ∀ t ∈ D.ordinaryDomain,
      Λ < ∑ l, c l * D.scale (Fin.append t (fun j => D.reference q (Fin.natAdd n j))) l := by
  have hT := flag_clock_tendsto D.flag D.flag_saturated D.flag.backgroundVariation D.backgroundBound
    D.backgroundBound_positive.le c ℓ hℓ hbefore
  have hev := hT.eventually_gt_atTop Λ
  unfold backgroundVariationFilter at hev
  rw [Filter.eventually_prod_principal_iff] at hev
  filter_upwards [hev] with q hq t ht
  rw [reference_scale_eq_variation D q ht]
  refine hq (D.background t) fun i => ?_
  have hb : ‖D.background t‖ ≤ D.backgroundBound := D.background_bounded t ht
  have hi : |D.background t i| ≤ ‖D.background t‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm _ i
  exact hi.trans hb

/-- A positive slope is dominated by the identity at infinity, from some point on. -/
private lemma eventually_slope_log_lt {slope : ℝ} (hslope : 0 < slope) :
    ∃ Λ : ℝ, ∀ x : ℝ, Λ ≤ x → slope * Real.log x < x := by
  have hO := Real.isLittleO_log_id_atTop.def (show (0 : ℝ) < 1 / (slope + 1) by positivity)
  obtain ⟨Λ, hΛ⟩ := Filter.eventually_atTop.mp hO
  refine ⟨max Λ 1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxΛ : Λ ≤ x := le_trans (le_max_left _ _) hx
  have h := hΛ x hxΛ
  simp only [id, Real.norm_eq_abs] at h
  have hxpos : 0 < x := by linarith
  rw [abs_of_pos hxpos] at h
  have h2 : slope * Real.log x ≤ slope * (1 / (slope + 1) * x) :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) hslope.le
  have hfrac : slope / (slope + 1) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have h3 : slope * (1 / (slope + 1) * x) = (slope / (slope + 1)) * x := by ring
  have h4 : (slope / (slope + 1)) * x < x := by nlinarith
  linarith

/-- The scale-clock functional of a real chart is continuous jointly in the free and ordinary variables, at a
point of the reference domain. -/
private lemma continuousAt_scaleClock {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
    (D : RealFlagCoordinates F n b) (c : Fin m → ℝ) (g : Space n → ℝ) {s : Space k} {t : Space n}
    (hs : s ∈ D.freeDomain) (ht : t ∈ D.ordinaryDomain) (hg : ContinuousAt g t) :
    ContinuousAt (fun z : Space k × Space n => ∑ l, c l * D.scale (Fin.append z.2 z.1) l + g z.2) (s, t) := by
  have happend : Continuous (fun z : Space k × Space n => Fin.append z.2 z.1) := by
    apply continuous_pi
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact (continuous_apply j).comp continuous_snd
    · simp only [Fin.append_right]
      exact (continuous_apply j).comp continuous_fst
  have hmem : Fin.append t s ∈ {x : Space (n + k) |
      (fun j => x (Fin.castAdd k j)) ∈ D.ordinaryDomain ∧ (fun j => x (Fin.natAdd n j)) ∈ D.freeDomain} := by
    simp only [Set.mem_setOf_eq, Fin.append_left, Fin.append_right]
    exact ⟨ht, hs⟩
  have hscale : ContinuousAt D.scale (Fin.append t s) := (D.scale_analytic _ hmem).continuousAt
  have hcomp : ContinuousAt (fun z : Space k × Space n => D.scale (Fin.append z.2 z.1)) (s, t) :=
    ContinuousAt.comp (f := fun z : Space k × Space n => Fin.append z.2 z.1) (x := (s, t)) hscale
      happend.continuousAt
  have hl : ∀ l : Fin m, ContinuousAt (fun z : Space k × Space n => c l * D.scale (Fin.append z.2 z.1) l)
      (s, t) := fun l =>
    continuousAt_const.mul ((continuous_apply l).continuousAt.comp hcomp)
  have hsum : ContinuousAt (fun z : Space k × Space n => ∑ l, c l * D.scale (Fin.append z.2 z.1) l) (s, t) :=
    tendsto_finsetSum Finset.univ fun l _ => hl l
  exact hsum.add (hg.comp continuous_snd.continuousAt)

/-- The bounded arguments of a real point are its layout with the clock slots removed. -/
private lemma layout_bounded_eq {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
    {w v : Space a} (hv : (PrimitiveCertificate.mixed S C).withoutClocks w = v) :
    C.layout v = (0, 0, (C.layout w).2.2.1, (C.layout w).2.2.2.1, (C.layout w).2.2.2.2.1,
      (C.layout w).2.2.2.2.2) := by
  subst hv
  simp only [PrimitiveCertificate.withoutClocks]
  generalize hl : C.layout w = y
  rcases y with ⟨L, W, e, d, z, η⟩
  simp

/-- An admitted argument has its coefficient components inside the admitted radii. -/
private lemma admitted_bounds_of {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
    {w : Space a} (hw : w ∈ K.domain) :
    ‖(C.layout w).2.2.1‖ < C.amplitude ∧ ‖(C.layout w).2.2.2.1‖ < C.amplitude ∧
      |(C.layout w).2.2.2.2.1 - S.stateCenter| < C.inputRadius ∧
      ‖(C.layout w).2.2.2.2.2 - S.parameterCenter‖ < C.parameterSlack := by
  have h := (C.admitted w).mp hw
  obtain ⟨-, -, -, -, -, -, -, he, hd, hz, hη⟩ := h
  exact ⟨he, hd, hz, hη⟩

/-- Real comparable-clock data give membership in the complex comparable domain. -/
private lemma mem_mixedComparableDomain_of_real {c₀ threshold slope δ₀ Λ M L₀ L₁ : ℝ}
    (hδ : 0 < δ₀) (hΛpos : 0 < Λ) (hΛthr : threshold < Λ)
    (hΛlog : ∀ x : ℝ, Λ ≤ x → slope * Real.log x < x)
    (hΛM : M < δ₀ * Λ) (hΛL : Λ ≤ L₀) (hH : |L₁ - c₀ * L₀| ≤ M) :
    ((L₀ : ℂ), (L₁ : ℂ)) ∈ mixedComparableDomain c₀ threshold slope δ₀ := by
  have hL₀ : 0 < L₀ := lt_of_lt_of_le hΛpos hΛL
  have hHlt : |L₁ - c₀ * L₀| < δ₀ * L₀ :=
    lt_of_le_of_lt hH (lt_of_lt_of_le hΛM (mul_le_mul_of_nonneg_left hΛL hδ.le))
  have hL₀ne : (L₀ : ℂ) ≠ 0 := by exact_mod_cast hL₀.ne'
  refine ⟨?_, ?_, ?_⟩
  · show (L₀ : ℂ) ∈ clockSector threshold slope
    simp only [clockSector, Set.mem_setOf_eq, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hL₀]
    exact ⟨lt_of_lt_of_le hΛthr hΛL, hΛlog L₀ hΛL⟩
  · show ‖(L₁ : ℂ) / (L₀ : ℂ) - (c₀ : ℂ)‖ < δ₀
    have hq : (L₁ : ℂ) / (L₀ : ℂ) - (c₀ : ℂ) = (((L₁ - c₀ * L₀) / L₀ : ℝ) : ℂ) := by
      push_cast
      rw [sub_div, mul_div_assoc, div_self hL₀ne, mul_one]
    rw [hq, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hL₀, div_lt_iff₀ hL₀]
    exact hHlt
  · show |((L₁ : ℂ) - (c₀ : ℂ) * (L₀ : ℂ)).re| < δ₀ * (L₀ : ℂ).re
    refine (Complex.abs_re_le_norm _).trans_lt ?_
    have hq : (L₁ : ℂ) - (c₀ : ℂ) * (L₀ : ℂ) = ((L₁ - c₀ * L₀ : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hq, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
    exact hHlt

/- Proof sketch. `x := complexify (Fin.append t s)` for `t ∈ ball b E'.radius` (`E' := X.extension`, radius
 for `t ∈ ball b E'.radius` (`E' := X.extension`, radius
`min E.radius (X.radius/2)`) and `s` near the reference free input. Ordinary part `complexify t` lies in the restricted data
domain (`ball_domain`, `|t - b| < X.radius/2`). Real points: the passage point is the complexified layout of the actual kernel
argument (`clock_identity`, `bounded_identity`, real agreement of the extensions): the coefficient point is the kernel point of
admitted arguments, in the `1×` box (`C.admitted`, `hC`) `⊆ 5/4` box; the clocks are real with `L → ∞` uniformly in `t` on the
compact closed ball as the reference free input runs to infinity (`D.reference`, flag scales of the free coordinates diverge
along the reference sequence, `FlagSequence.diverges`/`hierarchy`, the primary clock `∑ c_l Z_l + o` with leading positive
coefficient) and `W / L = c₀ + H / L → c₀` (`X.proportional`, bounded real detuning), so eventually `L` is in the passage
sector and `|W / L - c₀| < ratioRadius`. The condition holds on a neighbourhood of the reference input (continuity in `s`,
compactness of the closed `t`-ball), hence the reference input is eventually in the interior. -/
/-- The reference free inputs eventually lie in the free domain of the chart choice. -/
theorem mixed_reference_free {G : MixedTreeCoefficients S} {c₀ : ℝ}
    (hC : (mixedTreeSize G).Compatible C) {A : PrimitiveFlagMap (.mixed S C) D}
    (E₀ : FlagChartExtension D) (Y : MixedChartData A E₀) (ρ : ℝ) (hρ : 0 < ρ) (P : MixedComparablePassage G c₀)
    (hprop : clockCoefficients (A.clockExpression 1) = c₀ • clockCoefficients (A.clockExpression 0)) :
    ∀ᶠ q in atTop, (fun j => D.reference q (Fin.natAdd n j)) ∈ mixedFreeDomain P (Y.restrict ρ hρ) := by
  classical
  have hp0 : (A.clockExpression 0).IsPrimary := A.large_clock_regime.1
  have hp1 : (A.clockExpression 1).IsPrimary := A.large_clock_regime.2.1
  obtain ⟨Q0, hQ0ord, hQ0coef⟩ : ∃ Q : PrimaryCombination D,
      clockOrdinaryPart (A.clockExpression 0) = Q.ordinary.value ∧
        clockCoefficients (A.clockExpression 0) = Q.coefficient := by
    obtain ⟨r, hr⟩ := mixedClock_primary_exists hp0
    exact ⟨A.primary r, by rw [hr]; rfl, by rw [hr]; rfl⟩
  obtain ⟨Q1, hQ1ord, hQ1coef⟩ : ∃ Q : PrimaryCombination D,
      clockOrdinaryPart (A.clockExpression 1) = Q.ordinary.value ∧
        clockCoefficients (A.clockExpression 1) = Q.coefficient := by
    obtain ⟨r, hr⟩ := mixedClock_primary_exists hp1
    exact ⟨A.primary r, by rw [hr]; rfl, by rw [hr]; rfl⟩
  obtain ⟨ℓ, hℓpos, hℓbefore⟩ : ∃ ℓ : Fin m, 0 < clockCoefficients (A.clockExpression 0) ℓ ∧
      ∀ j, j < ℓ → clockCoefficients (A.clockExpression 0) j = 0 := by
    obtain ⟨ℓ, hℓ, hb⟩ := Q0.positive_leading
    exact ⟨ℓ, by rw [hQ0coef]; exact hℓ, fun j hj => by rw [hQ0coef]; exact hb j hj⟩
  have hcoef : ∀ l, clockCoefficients (A.clockExpression 1) l =
      c₀ * clockCoefficients (A.clockExpression 0) l := by
    intro l
    have h := congrFun hprop l
    simpa [Pi.smul_apply, smul_eq_mul] using h
  have hgc : ∀ t ∈ D.ordinaryDomain, ContinuousAt (clockOrdinaryPart (A.clockExpression 0)) t :=
    fun t ht => by rw [hQ0ord]; exact (Q0.ordinary.analytic t ht).continuousAt
  have hgb0 : ∀ t ∈ D.ordinaryDomain, |clockOrdinaryPart (A.clockExpression 0) t| ≤ Q0.ordinary.bound :=
    fun t ht => by rw [hQ0ord]; exact Q0.ordinary.bounded t ht
  have hgb1 : ∀ t ∈ D.ordinaryDomain, |clockOrdinaryPart (A.clockExpression 1) t| ≤ Q1.ordinary.bound :=
    fun t ht => by rw [hQ1ord]; exact Q1.ordinary.bounded t ht
  -- constants: the comparable level Λ
  obtain ⟨Λ₂, hΛ₂⟩ := eventually_slope_log_lt P.slope_positive
  have hδ : 0 < P.ratioRadius := P.ratioRadius_positive
  set M : ℝ := Q1.ordinary.bound + |c₀| * Q0.ordinary.bound with hMdef
  set Λ : ℝ := max (max 1 (P.threshold + 1)) (max (M / P.ratioRadius + 1) Λ₂) with hΛdef
  have hΛ1 : 1 ≤ Λ := le_trans (le_max_left 1 (P.threshold + 1)) (le_max_left _ _)
  have hΛthr : P.threshold < Λ :=
    lt_of_lt_of_le (by linarith [le_max_right 1 (P.threshold + 1)])
      (le_trans (le_max_right 1 (P.threshold + 1)) (le_max_left _ _))
  have hΛδ : M / P.ratioRadius + 1 ≤ Λ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hΛlog : ∀ x : ℝ, Λ ≤ x → P.slope * Real.log x < x := fun x hx =>
    hΛ₂ x (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx)
  have hΛpos : 0 < Λ := by linarith
  have hMδ : M < P.ratioRadius * Λ := by
    have h1 : P.ratioRadius * (M / P.ratioRadius + 1) ≤ P.ratioRadius * Λ :=
      mul_le_mul_of_nonneg_left hΛδ hδ.le
    have h2 : P.ratioRadius * (M / P.ratioRadius + 1) = M + P.ratioRadius := by
      rw [mul_add, mul_one, mul_div_cancel₀ M hδ.ne']
    linarith
  -- the closed ordinary ball of the restricted chart, and the reference clock
  have hKD : Metric.closedBall b (E₀.restrict ρ hρ).radius ⊆ D.ordinaryDomain :=
    (E₀.restrict ρ hρ).ball_inside
  have hK : IsCompact (Metric.closedBall b (E₀.restrict ρ hρ).radius) := isCompact_closedBall _ _
  have hqev := reference_clock_eventually D (clockCoefficients (A.clockExpression 0)) ℓ hℓpos hℓbefore
    (Λ + Q0.ordinary.bound)
  filter_upwards [hqev] with q hq
  have hsq : (fun j => D.reference q (Fin.natAdd n j)) ∈ D.freeDomain := D.reference_free q
  -- the comparable level holds on the closed ball for the free inputs near the reference input
  have hgood : ∀ᶠ s in nhds (fun j => D.reference q (Fin.natAdd n j)),
      ∀ t ∈ Metric.closedBall b (E₀.restrict ρ hρ).radius,
        Λ < ∑ l, clockCoefficients (A.clockExpression 0) l * D.scale (Fin.append t s) l +
          clockOrdinaryPart (A.clockExpression 0) t := by
    refine hK.eventually_forall_of_forall_eventually (fun t ht => ?_)
    have hval : Λ < ∑ l, clockCoefficients (A.clockExpression 0) l *
        D.scale (Fin.append t (fun j => D.reference q (Fin.natAdd n j))) l +
        clockOrdinaryPart (A.clockExpression 0) t := by
      have h1 := hq t (hKD ht)
      have h2 := neg_abs_le (clockOrdinaryPart (A.clockExpression 0) t)
      have h3 := hgb0 t (hKD ht)
      linarith
    exact (continuousAt_scaleClock D (clockCoefficients (A.clockExpression 0))
      (clockOrdinaryPart (A.clockExpression 0)) hsq (hKD ht) (hgc t (hKD ht))).tendsto.eventually_const_lt hval
  have hfree' : ∀ᶠ s in nhds (fun j => D.reference q (Fin.natAdd n j)), s ∈ D.freeDomain :=
    D.free_open.mem_nhds hsq
  have hnhds := hfree'.and hgood
  rw [mixedFreeDomain, mem_interior_iff_mem_nhds]
  filter_upwards [hnhds] with s hs
  refine ⟨hs.1, fun t ht => ?_⟩
  have hKt : t ∈ Metric.closedBall b (E₀.restrict ρ hρ).radius := Metric.ball_subset_closedBall ht
  have htD : t ∈ D.ordinaryDomain := hKD hKt
  have hsD : s ∈ D.freeDomain := hs.1
  have hL := hs.2 t hKt
  have hx : Fin.append t s ∈ D.domain :=
    ⟨by simpa only [Fin.append_left] using htD, by simpa only [Fin.append_right] using hsD⟩
  simp only [mixedCentralDomain, Set.mem_setOf_eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [complexOrdinaryPart_complexify_append]
    exact ⟨⟨⟨(E₀.restrict ρ hρ).ball_domain t ht, ((Y.restrict ρ hρ).clock 0).ball_domain t ht⟩,
      ((Y.restrict ρ hρ).clock 1).ball_domain t ht⟩,
      Set.mem_iInter.2 fun j => ((Y.restrict ρ hρ).bounded j).ball_domain t ht⟩
  · have hc0 := flagComplexClock_real (E₀.restrict ρ hρ) (A.clockExpression 0) ((Y.restrict ρ hρ).clock 0)
      ht hsD
    have hc1 := flagComplexClock_real (E₀.restrict ρ hρ) (A.clockExpression 1) ((Y.restrict ρ hρ).clock 1)
      ht hsD
    have hdet : (∑ l, clockCoefficients (A.clockExpression 1) l * D.scale (Fin.append t s) l +
          clockOrdinaryPart (A.clockExpression 1) t) -
        c₀ * (∑ l, clockCoefficients (A.clockExpression 0) l * D.scale (Fin.append t s) l +
          clockOrdinaryPart (A.clockExpression 0) t) =
        clockOrdinaryPart (A.clockExpression 1) t - c₀ * clockOrdinaryPart (A.clockExpression 0) t := by
      have hsum : ∑ l, clockCoefficients (A.clockExpression 1) l * D.scale (Fin.append t s) l =
          c₀ * ∑ l, clockCoefficients (A.clockExpression 0) l * D.scale (Fin.append t s) l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [hcoef l]; ring
      rw [hsum]
      ring
    have hH : |(∑ l, clockCoefficients (A.clockExpression 1) l * D.scale (Fin.append t s) l +
          clockOrdinaryPart (A.clockExpression 1) t) -
        c₀ * (∑ l, clockCoefficients (A.clockExpression 0) l * D.scale (Fin.append t s) l +
          clockOrdinaryPart (A.clockExpression 0) t)| ≤ M := by
      rw [hdet]
      calc |clockOrdinaryPart (A.clockExpression 1) t - c₀ * clockOrdinaryPart (A.clockExpression 0) t|
          ≤ |clockOrdinaryPart (A.clockExpression 1) t| + |c₀ * clockOrdinaryPart (A.clockExpression 0) t| :=
            abs_sub _ _
        _ ≤ Q1.ordinary.bound + |c₀| * Q0.ordinary.bound := by
            rw [abs_mul]
            exact add_le_add (hgb1 t htD) (mul_le_mul_of_nonneg_left (hgb0 t htD) (abs_nonneg _))
    rw [MixedChartData.point, hc0, hc1]
    exact mem_mixedComparableDomain_of_real hδ hΛpos hΛthr hΛlog hMδ hL.le hH
  · have hbi := A.bounded_identity (Fin.append t s) hx
    rw [show (fun j => Fin.append t s (Fin.castAdd k j)) = t from funext fun j => Fin.append_left t s j] at hbi
    have hvLay := layout_bounded_eq hbi
    obtain ⟨he, hd, hz, hη⟩ := admitted_bounds_of (A.admitted (Fin.append t s) hx)
    have hvals : (fun j => ((Y.restrict ρ hρ).bounded j).value
        (complexOrdinaryPart (complexify (Fin.append t s)))) = complexify (A.boundedArguments t) := by
      funext j
      rw [complexOrdinaryPart_complexify_append]
      exact ((Y.restrict ρ hρ).bounded j).real_agreement t ht
    rw [MixedChartData.point, hvals, mixedComplexLayout_complexify_point]
    exact mixedDirection_mem_coefficientBox (B := (mixedTreeSize G).toMixedLibraryBounds) hC hvLay he hd hz hη

/-- Every mixed flag map has holomorphic ordinary data near the closed ordinary ball. -/
theorem nonempty_mixedChartData (A : PrimitiveFlagMap (.mixed S C) D) (E : FlagChartExtension D) :
    Nonempty (MixedChartData A E) := by
  classical
  have hclock (i : Fin 2) : Nonempty (FlagOrdinaryExtension E (clockOrdinaryPart (A.clockExpression i))) :=
    flagOrdinaryExtension_complete E (analyticOnNhd_clockOrdinaryPart_complete (A.clockExpression i))
  have hbounded (j : Fin a) : Nonempty (FlagOrdinaryExtension E (fun t => A.boundedArguments t j)) := by
    let π : Space a →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have hπ : AnalyticOnNhd ℝ π Set.univ := π.analyticOnNhd Set.univ
    have hcomp : AnalyticOnNhd ℝ (π ∘ A.boundedArguments) D.ordinaryDomain :=
      hπ.comp A.bounded_analytic (fun _ _ => Set.mem_univ _)
    apply flagOrdinaryExtension_complete E
    convert hcomp using 1
    ext t
    simp [π]
  exact ⟨{ clock := fun i => Classical.choice (hclock i), bounded := fun j => Classical.choice (hbounded j) }⟩

/-- The complexified germ point lies in the ordinary domain of chart data. -/
theorem germ_mem_mixedChartData_ordinaryDomain {A : PrimitiveFlagMap (.mixed S C) D} (Y : MixedChartData A E) :
    (fun j => (b j : ℂ)) ∈ Y.ordinaryDomain := by
  have hb : b ∈ Metric.ball b E.radius := Metric.mem_ball_self E.radius_positive
  exact ⟨⟨⟨E.ball_domain b hb, (Y.clock 0).ball_domain b hb⟩, (Y.clock 1).ball_domain b hb⟩,
    Set.mem_iInter.2 fun j => (Y.bounded j).ball_domain b hb⟩

end Hilbert16.MixedLayers
