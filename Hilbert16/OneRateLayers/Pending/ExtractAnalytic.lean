import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.ExtractSum
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.Retest.PrefixSupport
/-!
# Extractions are holomorphic
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {E : FlagChartExtension C}

/-! ### Finitely many matching multi-indices and the finite-sum form

Only finitely many multi-indices match a prefix, because every small argument has a
lexicographically positive shift exponent. The argument is repeated here so that this file
does not depend on the separately stated finiteness lemmas. -/

/-- A tuple whose first nonzero coordinate is negative is negative in the lexicographic order. -/
private theorem extract_exponent_neg_of_leading {m : ℕ} {v : Space m} {j : Fin m}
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
      · simpa [hzeroHead]
      · rw [exponentOfCoordinates_zero m]
        exact ih (v := Fin.tail v) (j := j')
          (by simpa only [Fin.tail, hj'] using hj) (by
            intro l hl
            apply hzero l.succ
            rw [← hj']
            exact Fin.succ_lt_succ_iff.mpr hl)

private theorem extract_firstIndex_eq_of_exists {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) :
    flagFirstIndex ν = Nat.find h := by
  classical
  simp only [flagFirstIndex]
  exact dif_pos h

private theorem extract_firstIndex_ne_zero_of_exists {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) {hf : flagFirstIndex ν < m} :
    ν ⟨flagFirstIndex ν, hf⟩ ≠ 0 := by
  have hidx : (⟨flagFirstIndex ν, hf⟩ : Fin m) = ⟨Nat.find h, (Nat.find_spec h).1⟩ := by
    apply Fin.ext
    exact extract_firstIndex_eq_of_exists h
  intro hzero
  exact (Nat.find_spec h).2 (by rwa [hidx] at hzero)

private theorem extract_firstIndex_zero_of_lt {m : ℕ} {ν : Space m} {l : ℕ} (hl : l < m)
    (h : l < flagFirstIndex ν) : ν ⟨l, hl⟩ = 0 := by
  classical
  by_contra hne
  have hex : ∃ l' : ℕ, ∃ hl' : l' < m, ν ⟨l', hl'⟩ ≠ 0 := ⟨l, hl, hne⟩
  rw [extract_firstIndex_eq_of_exists hex] at h
  exact Nat.find_min hex h ⟨hl, hne⟩

/-- The first nonzero coordinate of a lexicographically positive exponent tuple is positive. -/
private theorem extract_firstIndex_pos {m : ℕ} {ν : Space m} (hpos : 0 < exponentOfCoordinates m ν)
    {hf : flagFirstIndex ν < m} : 0 < ν ⟨flagFirstIndex ν, hf⟩ := by
  have hne : ν = 0 → False := by
    intro h0
    rw [h0, exponentOfCoordinates_zero] at hpos
    exact lt_irrefl _ hpos
  have hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 := by
    by_contra h
    push_neg at h
    exact hne (funext fun l => h l.val l.isLt)
  have hnor : ν ⟨flagFirstIndex ν, hf⟩ ≠ 0 := extract_firstIndex_ne_zero_of_exists hex
  rcases lt_trichotomy (ν ⟨flagFirstIndex ν, hf⟩) 0 with hneg | heq | hgt
  · have hbefore : ∀ l, l < (⟨flagFirstIndex ν, hf⟩ : Fin m) → ν l = 0 := by
      intro l hl
      exact extract_firstIndex_zero_of_lt l.isLt hl
    have := extract_exponent_neg_of_leading hneg hbefore
    exact absurd this (not_lt.mpr hpos.le)
  · exact absurd heq hnor
  · exact hgt

/-- At a band `j ≤ m` only finitely many multi-indices match a given prefix: each argument
whose first index is below `j` carries a positive leading coordinate, so the matching
conditions bound every entry level by level. -/
private theorem FlagPresentation.extract_matches_finite (P : FlagPresentation E) (j : ℕ)
    (hj : j ≤ m) (α : Space j) : {β : Fin P.count → ℕ | P.Matches j hj α β}.Finite := by
  classical
  have key : ∀ l : ℕ, l ≤ j → ∃ B : Fin P.count → ℕ, ∀ β : Fin P.count → ℕ,
      (∀ t, l ≤ flagFirstIndex (P.exponent t) → β t = 0) →
      (∀ l' : Fin j, l'.val < l →
        ∑ t, (β t : ℝ) * P.exponent t ⟨l'.val, lt_of_lt_of_le l'.isLt hj⟩ = α l') →
      ∀ t, β t ≤ B t := by
    intro l hl
    induction l with
    | zero => exact ⟨fun _ => 0, fun β hsupp _ t => by
        rw [hsupp t (Nat.zero_le _)]⟩
    | succ l ih =>
      obtain ⟨B, hB⟩ := ih (Nat.le_of_succ_le hl)
      have hlj : l < j := Nat.lt_of_succ_le hl
      let ν : Fin P.count → ℝ := fun t => P.exponent t ⟨l, lt_of_lt_of_le hlj hj⟩
      let R : ℝ := α ⟨l, hlj⟩ + ∑ s, (B s : ℝ) * |ν s|
      refine ⟨fun t => if flagFirstIndex (P.exponent t) = l then Nat.ceil (R / ν t) else B t, ?_⟩
      intro β hsupp hrows t
      have hνzero : ∀ s, l < flagFirstIndex (P.exponent s) → ν s = 0 :=
        fun s hs => extract_firstIndex_zero_of_lt (lt_of_lt_of_le hlj hj) hs
      have hνpos : ∀ s, flagFirstIndex (P.exponent s) = l → 0 < ν s := by
        intro s hs
        have hfm : flagFirstIndex (P.exponent s) < m := by
          rw [hs]; exact lt_of_lt_of_le hlj hj
        have hp := extract_firstIndex_pos (P.exponent_positive s) (hf := hfm)
        simpa only [ν, hs] using hp
      -- the vector with the arguments of first index `l` deleted
      let β' : Fin P.count → ℕ := fun s => if flagFirstIndex (P.exponent s) < l then β s else 0
      have hβ'supp : ∀ s, l ≤ flagFirstIndex (P.exponent s) → β' s = 0 := by
        intro s hs
        show (if flagFirstIndex (P.exponent s) < l then β s else 0) = 0
        rw [if_neg (Nat.not_lt.mpr hs)]
      have hβ'rows : ∀ l' : Fin j, l'.val < l →
          ∑ s, (β' s : ℝ) * P.exponent s ⟨l'.val, lt_of_lt_of_le l'.isLt hj⟩ = α l' := by
        intro l' hl'
        rw [← hrows l' (by omega)]
        apply Finset.sum_congr rfl
        intro s _
        by_cases hs : flagFirstIndex (P.exponent s) < l
        · simp only [β', if_pos hs]
        · have hz : P.exponent s ⟨l'.val, lt_of_lt_of_le l'.isLt hj⟩ = 0 :=
            extract_firstIndex_zero_of_lt (lt_of_lt_of_le l'.isLt hj) (by omega)
          simp only [β', if_neg hs, Nat.cast_zero, zero_mul, hz, mul_zero]
      have hβ'bound := hB β' hβ'supp hβ'rows
      by_cases ht : flagFirstIndex (P.exponent t) = l
      · have hνt : 0 < ν t := hνpos t ht
        have hrow := hrows ⟨l, hlj⟩ (Nat.lt_succ_self l)
        -- split the row sum into the levels below `l` and the level `l`
        have hoff : ∀ s, ¬ flagFirstIndex (P.exponent s) = l → ¬ flagFirstIndex (P.exponent s) < l →
            (β s : ℝ) * ν s = 0 := by
          intro s h1 h2
          have : l < flagFirstIndex (P.exponent s) := by omega
          rw [hνzero s this, mul_zero]
        have hlow : -(∑ s, (B s : ℝ) * |ν s|) ≤
            ∑ s ∈ Finset.univ.filter (fun s => flagFirstIndex (P.exponent s) < l),
              (β s : ℝ) * ν s := by
          have hterm : ∀ s, -((B s : ℝ) * |ν s|) ≤ (β s : ℝ) * ν s := by
            intro s
            by_cases hs : flagFirstIndex (P.exponent s) < l
            · have hbs : β s ≤ B s := by
                have := hβ'bound s
                simpa only [β', if_pos hs] using this
              have h1 : (β s : ℝ) * (-|ν s|) ≤ (β s : ℝ) * ν s :=
                mul_le_mul_of_nonneg_left (neg_abs_le (ν s)) (Nat.cast_nonneg _)
              have h2 : (B s : ℝ) * (-|ν s|) ≤ (β s : ℝ) * (-|ν s|) := by
                apply mul_le_mul_of_nonpos_right _ (neg_nonpos.mpr (abs_nonneg (ν s)))
                simpa using hbs
              nlinarith [h1, h2]
            · by_cases hsl : flagFirstIndex (P.exponent s) = l
              · have hpos := hνpos s hsl
                nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (β s)) hpos.le,
                  mul_nonneg (Nat.cast_nonneg (α := ℝ) (B s)) (abs_nonneg (ν s))]
              · have hνs : ν s = 0 := hνzero s (by omega)
                simp [hνs]
          calc -(∑ s, (B s : ℝ) * |ν s|) = ∑ s, -((B s : ℝ) * |ν s|) := by
                rw [← Finset.sum_neg_distrib]
            _ ≤ ∑ s ∈ Finset.univ.filter (fun s => flagFirstIndex (P.exponent s) < l),
                  -((B s : ℝ) * |ν s|) := by
                have hcomp : (∑ s ∈ Finset.univ.filter
                    (fun s => ¬ flagFirstIndex (P.exponent s) < l),
                      -((B s : ℝ) * |ν s|)) ≤ 0 :=
                  Finset.sum_nonpos fun s _ =>
                    neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
                have hsplit2 := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
                  (p := fun s => flagFirstIndex (P.exponent s) < l)
                  (f := fun s => -((B s : ℝ) * |ν s|))
                linarith [hsplit2]
            _ ≤ ∑ s ∈ Finset.univ.filter (fun s => flagFirstIndex (P.exponent s) < l),
                  (β s : ℝ) * ν s :=
                Finset.sum_le_sum fun s _ => hterm s
        have hgroup : (β t : ℝ) * ν t ≤
            ∑ s ∈ Finset.univ.filter (fun s => flagFirstIndex (P.exponent s) = l), (β s : ℝ) * ν s := by
          refine Finset.single_le_sum (f := fun s => (β s : ℝ) * ν s) ?_
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
          intro s hs
          by_cases hse : flagFirstIndex (P.exponent s) = l
          · exact mul_nonneg (Nat.cast_nonneg _) (hνpos s hse).le
          · have := Finset.mem_filter.mp hs
            exact absurd this.2 hse
        have hsplit : (∑ s, (β s : ℝ) * ν s) =
            (∑ s ∈ Finset.univ.filter (fun s => flagFirstIndex (P.exponent s) = l), (β s : ℝ) * ν s) +
              ∑ s ∈ Finset.univ.filter (fun s => flagFirstIndex (P.exponent s) < l), (β s : ℝ) * ν s := by
          rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
            (p := fun s => flagFirstIndex (P.exponent s) = l)]
          congr 1
          refine (Finset.sum_subset ?_ ?_).symm
          · intro s hs
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
            omega
          · intro s hst hns
            exact hoff s (by simpa using hst) (by simpa using hns)
        simp only [if_pos ht]
        have hmain : (β t : ℝ) * ν t ≤ R := by
          have hrowν : (∑ s, (β s : ℝ) * ν s) = α ⟨l, hlj⟩ := by
            have h := hrow
            simpa only [ν] using h
          have h1 : (∑ s ∈ Finset.univ.filter (fun s => flagFirstIndex (P.exponent s) = l),
              (β s : ℝ) * ν s) = α ⟨l, hlj⟩ -
                ∑ s ∈ Finset.univ.filter (fun s => flagFirstIndex (P.exponent s) < l), (β s : ℝ) * ν s := by
            linarith [hsplit, hrowν]
          have h2 : α ⟨l, hlj⟩ - ∑ s ∈ Finset.univ.filter (fun s => flagFirstIndex (P.exponent s) < l),
              (β s : ℝ) * ν s ≤ R := by
            have hlow' := hlow
            dsimp only [R]
            linarith
          linarith
        have hb : (β t : ℝ) ≤ R / ν t := (le_div_iff₀ hνt).mpr hmain
        exact_mod_cast le_trans hb (Nat.le_ceil (R / ν t))
      · simp only [if_neg ht]
        by_cases hlt : flagFirstIndex (P.exponent t) < l
        · have := hβ'bound t
          simpa only [β', if_pos hlt] using this
        · have : β t = 0 := hsupp t (by omega)
          simp only [this, Nat.cast_zero]
          exact Nat.zero_le _
  obtain ⟨B, hB⟩ := key j le_rfl
  have hsub : {β : Fin P.count → ℕ | P.Matches j hj α β} ⊆
      ↑(Fintype.piFinset fun t => Finset.range (B t + 1)) := by
    intro β hβ
    obtain ⟨hsupp, hrows⟩ := hβ
    have hsupp' : ∀ t, j ≤ flagFirstIndex (P.exponent t) → β t = 0 := by
      intro t ht
      exact hsupp t (by
        show ¬ flagFirstIndex (P.exponent t) < j
        omega)
    refine Fintype.mem_piFinset.mpr fun t => ?_
    have hbt : β t ≤ B t := hB β hsupp' (fun l' _ => hrows l') t
    simp only [Finset.mem_range]
    omega
  exact (Fintype.piFinset fun t => Finset.range (B t + 1)).finite_toSet.subset hsub

/-- The extracted label function is the finite sum over the matching multi-indices. -/
private theorem FlagPresentation.extract_eq_sum_finite (P : FlagPresentation E) (j : ℕ)
    (hj : j ≤ m) (α : Space j) (x : ComplexSpace (n + k)) :
    P.extract j hj α x = ∑ β ∈ (P.extract_matches_finite j hj α).toFinset,
      smallTaylorCoeff P.value (P.pointAt j x) β * ∏ t, P.shifted j t x ^ β t := by
  classical
  have hfin := P.extract_matches_finite j hj α
  rw [FlagPresentation.extract]
  rw [finsum_eq_sum_of_support_subset _
    (s := hfin.toFinset) (f := fun β => if P.Matches j hj α β then
      smallTaylorCoeff P.value (P.pointAt j x) β * ∏ t, P.shifted j t x ^ β t else 0)]
  · apply Finset.sum_congr rfl
    intro β hβ
    have hmem : P.Matches j hj α β := (Set.Finite.mem_toFinset hfin).mp hβ
    simp only [hmem, if_true]
  · intro β hβ
    simp only [Function.mem_support] at hβ
    by_contra hmem
    have hnot : ¬ P.Matches j hj α β := fun h => hmem ((Set.Finite.mem_toFinset hfin).mpr h)
    simp only [hnot, if_false] at hβ
    exact hβ rfl

/-! ### Holomorphy of the building blocks

The flag scales are built from a triangular system of `Complex.exp`, sums and projections,
so they are holomorphic wherever the chart backgrounds are. -/

/-- A coordinate of a holomorphic function with values in a finite product is holomorphic. -/
private theorem extract_coord_analyticAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {p : ℕ} (i : Fin p) {g : X → ComplexSpace p} {x : X} (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun z => g z i) x :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin p => ℂ) i).analyticAt (g x)).comp hg

/-- The second component of a pair of pairs is holomorphic. -/
private theorem extract_snd_analyticAt (w : (ComplexSpace m × ComplexSpace k) × ComplexSpace m) :
    AnalyticAt ℂ (fun v : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => v.2) w :=
  analyticAt_snd

/-- The second component of the first component of a pair of pairs is holomorphic. -/
private theorem extract_fst_snd_analyticAt (w : (ComplexSpace m × ComplexSpace k) × ComplexSpace m) :
    AnalyticAt ℂ (fun v : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => v.1.2) w :=
  AnalyticAt.comp (g := fun p : ComplexSpace m × ComplexSpace k => p.2)
    (f := fun v : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => v.1) (x := w)
    analyticAt_snd analyticAt_fst

/-- The first component of the first component of a pair of pairs is holomorphic. -/
private theorem extract_fst_fst_analyticAt (w : (ComplexSpace m × ComplexSpace k) × ComplexSpace m) :
    AnalyticAt ℂ (fun v : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => v.1.1) w :=
  AnalyticAt.comp (g := fun p : ComplexSpace m × ComplexSpace k => p.1)
    (f := fun v : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => v.1) (x := w)
    analyticAt_fst analyticAt_fst

/-- One step of the triangular scale system is holomorphic jointly in the parameters and the
current iterate: a projection, or `Complex.exp` of a finite linear form. -/
private theorem extract_scaleStep_analytic (F : FlagSignature m k) (i : Fin m) :
    AnalyticOnNhd ℂ (fun w : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
      flagScaleStep F w.1.1 w.1.2 w.2 i) univ := by
  by_cases h : i ∈ Set.range F.freeNode
  · have hfun : (fun w : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
        flagScaleStep F w.1.1 w.1.2 w.2 i) = fun w => w.1.2 (Classical.choose h) := by
      funext w
      simp only [flagScaleStep, dif_pos h]
    rw [hfun]
    intro w _
    exact extract_coord_analyticAt (Classical.choose h) (extract_fst_snd_analyticAt w)
  · have hfun : (fun w : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
        flagScaleStep F w.1.1 w.1.2 w.2 i) =
        fun w => Complex.exp (∑ j, (F.coefficient i j : ℂ) * w.2 j + w.1.1 i) := by
      funext w
      simp only [flagScaleStep, dif_neg h]
    rw [hfun]
    intro w _
    refine AnalyticAt.cexp' ?_
    refine AnalyticAt.add ?_ ?_
    · refine Finset.analyticAt_fun_sum Finset.univ (fun j _ => ?_)
      exact analyticAt_const.mul (extract_coord_analyticAt j (extract_snd_analyticAt w))
    · exact extract_coord_analyticAt i (extract_fst_fst_analyticAt w)

/-- The iterates of the scale system are holomorphic on the whole parameter space. -/
private theorem extract_scaleVector_analytic (F : FlagSignature m k) (r : ℕ) :
    AnalyticOnNhd ℂ (fun z : ComplexSpace m × ComplexSpace k =>
      (flagScaleStep F z.1 z.2)^[r] 0) univ := by
  induction r with
  | zero =>
    intro z _
    exact analyticAt_const
  | succ r ih =>
    have hstep : AnalyticOnNhd ℂ (fun w : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
        flagScaleStep F w.1.1 w.1.2 w.2) univ := by
      intro w _
      exact AnalyticAt.pi fun i => extract_scaleStep_analytic F i w (Set.mem_univ _)
    have hpair : AnalyticOnNhd ℂ (fun z : ComplexSpace m × ComplexSpace k =>
        (z, (flagScaleStep F z.1 z.2)^[r] 0)) univ := by
      intro z hz
      exact analyticAt_id.prod (ih z hz)
    have hcomp := hstep.comp hpair (fun _ _ => Set.mem_univ _)
    intro z hz
    simp only [Function.iterate_succ_apply']
    exact hcomp z hz

/-- The vector of flag scales is holomorphic in the background and free parts. -/
private theorem extract_scaleVector_analyticAt (F : FlagSignature m k)
    (q : ComplexSpace m × ComplexSpace k) :
    AnalyticAt ℂ (fun p : ComplexSpace m × ComplexSpace k => flagScaleVector F p.1 p.2) q :=
  extract_scaleVector_analytic F m q (Set.mem_univ _)

private theorem extract_complexOrdinaryPart_analyticAt (x : ComplexSpace (n + k)) :
    AnalyticAt ℂ (fun z : ComplexSpace (n + k) => complexOrdinaryPart z) x := by
  apply analyticAt_pi_iff.mpr
  intro j
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ)
    (Fin.castAdd k j)).analyticAt x

private theorem extract_complexFreePart_analyticAt (x : ComplexSpace (n + k)) :
    AnalyticAt ℂ (fun z : ComplexSpace (n + k) => complexFreePart z) x := by
  apply analyticAt_pi_iff.mpr
  intro j
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ)
    (Fin.natAdd n j)).analyticAt x

/-- The chart background, composed with the ordinary part, is holomorphic where the ordinary
part lies in the chart domain. -/
private theorem extract_background_analyticAt (E : FlagChartExtension C) {x : ComplexSpace (n + k)}
    (hx : complexOrdinaryPart x ∈ E.domain) :
    AnalyticAt ℂ (fun z : ComplexSpace (n + k) => E.background (complexOrdinaryPart z)) x :=
  (AnalyticAt.pi fun l => E.background_analytic l _ hx).comp
    (extract_complexOrdinaryPart_analyticAt x)

/-- The vector of complex flag scales is holomorphic where the ordinary part lies in the
chart domain. -/
private theorem extract_flagScales_analyticAt (E : FlagChartExtension C)
    {x : ComplexSpace (n + k)} (hx : complexOrdinaryPart x ∈ E.domain) :
    AnalyticAt ℂ (fun z : ComplexSpace (n + k) => flagScales E z) x := by
  have hinput : AnalyticAt ℂ (fun z : ComplexSpace (n + k) =>
      (E.background (complexOrdinaryPart z), complexFreePart z)) x :=
    (extract_background_analyticAt E hx).prod (extract_complexFreePart_analyticAt x)
  exact AnalyticAt.comp
    (g := fun q : ComplexSpace m × ComplexSpace k => flagScaleVector F q.1 q.2)
    (f := fun z : ComplexSpace (n + k) =>
      (E.background (complexOrdinaryPart z), complexFreePart z)) (x := x)
    (extract_scaleVector_analyticAt F (E.background (complexOrdinaryPart x), complexFreePart x))
    hinput

/-- Each complex flag scale is holomorphic where the ordinary part lies in the chart domain. -/
private theorem extract_flagScales_coord_analyticAt (E : FlagChartExtension C) (l : Fin m)
    {x : ComplexSpace (n + k)} (hx : complexOrdinaryPart x ∈ E.domain) :
    AnalyticAt ℂ (fun z : ComplexSpace (n + k) => flagScales E z l) x :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) l).analyticAt
    (flagScales E x)).comp (extract_flagScales_analyticAt E hx)

/-- The shift monomial `exp (-∑_{l ≥ j} ν_l Z_l)` is holomorphic where the ordinary part lies
in the chart domain. -/
private theorem extract_shift_analyticAt (E : FlagChartExtension C) (j : ℕ) (ν : Space m)
    {x : ComplexSpace (n + k)} (hx : complexOrdinaryPart x ∈ E.domain) :
    AnalyticAt ℂ (fun z : ComplexSpace (n + k) => flagShiftFrom E j ν z) x := by
  have hsum : AnalyticAt ℂ (fun z : ComplexSpace (n + k) =>
      ∑ l : Fin m, if j ≤ l.val then (ν l : ℂ) * flagScales E z l else 0) x := by
    apply Finset.analyticAt_fun_sum
    intro l _
    by_cases hl : j ≤ l.val
    · simp only [if_pos hl]
      exact analyticAt_const.mul (extract_flagScales_coord_analyticAt E l hx)
    · simp only [if_neg hl]
      exact analyticAt_const
  exact hsum.neg.cexp'

/-- A small-argument base of the extraction, holomorphic where the ordinary part lies in the
ordinary domain of the presentation. -/
private theorem extract_shifted_analyticAt (P : FlagPresentation E) (j : ℕ) (t : Fin P.count)
    {x : ComplexSpace (n + k)} (hx : complexOrdinaryPart x ∈ P.ordinaryDomain) :
    AnalyticAt ℂ (fun z : ComplexSpace (n + k) => P.shifted j t z) x :=
  (extract_shift_analyticAt E j (P.exponent t) (P.ordinaryDomain_chart hx)).mul
    ((P.factor_analytic t _ hx).comp (extract_complexOrdinaryPart_analyticAt x))

/-- The evaluation point of the Taylor extraction is holomorphic where the ordinary part lies
in the ordinary domain of the presentation. -/
private theorem extract_pointAt_analyticAt (P : FlagPresentation E) (j : ℕ)
    {x : ComplexSpace (n + k)} (hx : complexOrdinaryPart x ∈ P.ordinaryDomain) :
    AnalyticAt ℂ (fun z : ComplexSpace (n + k) => P.pointAt j z) x := by
  classical
  have hfirst : AnalyticAt ℂ (fun z : ComplexSpace (n + k) =>
      fun t : Fin P.count => if P.Early j t then (0 : ℂ) else P.argument t z) x := by
    apply AnalyticAt.pi
    intro t
    by_cases ht : P.Early j t
    · simp only [if_pos ht]
      exact analyticAt_const
    · simp only [if_neg ht]
      exact extract_shifted_analyticAt P 0 t hx
  exact hfirst.prod (extract_complexOrdinaryPart_analyticAt x)

/-- The Taylor coefficient in the small arguments is holomorphic in the evaluation point,
as long as the function is holomorphic on an open set containing it. -/
private theorem extract_smallTaylorCoeff_analyticAt {p : ℕ}
    (g : (Fin p → ℂ) × ComplexSpace n → ℂ) {U : Set ((Fin p → ℂ) × ComplexSpace n)}
    (hg : AnalyticOnNhd ℂ g U) (β : Fin p → ℕ) {y : (Fin p → ℂ) × ComplexSpace n}
    (hy : y ∈ U) :
    AnalyticAt ℂ (fun z => smallTaylorCoeff g z β) y := by
  have hD : AnalyticAt ℂ (iteratedFDeriv ℂ (multiIndexList β).length g) y :=
    hg.iteratedFDeriv (multiIndexList β).length y hy
  let v : Fin (multiIndexList β).length → (Fin p → ℂ) × ComplexSpace n :=
    fun r => ((Pi.single ((multiIndexList β).get r) 1 : Fin p → ℂ), (0 : ComplexSpace n))
  let L : ContinuousMultilinearMap ℂ
      (fun _ : Fin (multiIndexList β).length => (Fin p → ℂ) × ComplexSpace n) ℂ →L[ℂ] ℂ :=
    ContinuousMultilinearMap.apply ℂ _ ℂ v
  have hmul : AnalyticAt ℂ (fun z => L (iteratedFDeriv ℂ (multiIndexList β).length g z) *
      (∏ t, ((β t).factorial : ℂ))⁻¹) y :=
    ((L.analyticAt (iteratedFDeriv ℂ (multiIndexList β).length g y)).comp hD).mul
      (analyticAt_const (v := (∏ t, ((β t).factorial : ℂ))⁻¹) (x := y))
  have hfun : (fun z => smallTaylorCoeff g z β) = fun z =>
      L (iteratedFDeriv ℂ (multiIndexList β).length g z) * (∏ t, ((β t).factorial : ℂ))⁻¹ := by
    funext z
    rw [smallTaylorCoeff, div_eq_mul_inv]
    rfl
  rw [hfun]
  exact hmul

/-! ### The extraction is holomorphic -/

/-- The extracted label functions of a flag presentation are holomorphic on the extraction domain. -/
theorem FlagPresentation.analyticOnNhd_extract (P : FlagPresentation E) (j : ℕ) (hj : j ≤ m) (α : Space j) :
    AnalyticOnNhd ℂ (P.extract j hj α) (P.extractDomain j) := by
  intro x hx
  have hx' : complexOrdinaryPart x ∈ P.ordinaryDomain ∧ P.pointAt j x ∈ P.room := hx
  have hord : complexOrdinaryPart x ∈ P.ordinaryDomain := hx'.1
  have hroom : P.pointAt j x ∈ P.room := hx'.2
  have hfun : P.extract j hj α = fun y => ∑ β ∈ (P.extract_matches_finite j hj α).toFinset,
      smallTaylorCoeff P.value (P.pointAt j y) β * ∏ t, P.shifted j t y ^ β t := by
    funext y
    exact P.extract_eq_sum_finite j hj α y
  rw [hfun]
  apply Finset.analyticAt_fun_sum
  intro β _
  apply AnalyticAt.mul
  · exact (extract_smallTaylorCoeff_analyticAt P.value P.analytic β hroom).comp
      (extract_pointAt_analyticAt P j hord)
  · exact Finset.analyticAt_fun_prod Finset.univ
      (fun t _ => (extract_shifted_analyticAt P j t hord).pow (β t))

end Hilbert16.OneRateLayers
