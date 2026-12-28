import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.MatchSum
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TaylorSlotPower
import Hilbert16.AdditiveA.PrefixBallDefs
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.Retest.PrefixSupport
/-! # Truncation of the double formal kernels -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A matched multi-index has a single extracted slot below the bound at the next index: if the first
index of the exponent of `t₀` is `u < j` and its `u`-th coordinate is `e > 0`, then `β t₀` is below
`matchesBoundAux` at `u + 1`. This is the one-slot case of the degree bound of matched indices. -/
private theorem matched_single_lt_matchesBoundAux {E : FlagChartExtension D}
    (P : FlagPresentation E) (hp : 0 < P.count) (j : ℕ) (hj : j ≤ m) (α : Space j)
    {β : Fin P.count → ℕ} (hβ : P.Matches j hj α β) (u : ℕ) (hu : u < j)
    (t₀ : Fin P.count) (e : ℝ) (he : 0 < e)
    (hf₀ : flagFirstIndex (P.exponent t₀) = u)
    (he₀ : P.exponent t₀ ⟨u, lt_of_lt_of_le hu hj⟩ = e) :
    β t₀ < matchesBoundAux P j hj α (u + 1) := by
  classical
  have hum : u < m := lt_of_lt_of_le hu hj
  have hlow : ∀ t : Fin P.count, t ≠ t₀ →
      -((matchesBoundAux P j hj α u : ℝ) * |P.exponent t ⟨u, hum⟩|) ≤
        (β t : ℝ) * P.exponent t ⟨u, hum⟩ := by
    intro t _
    rcases lt_trichotomy (flagFirstIndex (P.exponent t)) u with hlt | heq | hgt
    · have hβt : β t ≤ matchesBoundAux P j hj α u :=
        matches_le_boundAux P j hj α hp hβ u hu.le t hlt
      have hβt' : (β t : ℝ) ≤ (matchesBoundAux P j hj α u : ℝ) := by exact_mod_cast hβt
      have h1 : -(|P.exponent t ⟨u, hum⟩|) ≤ P.exponent t ⟨u, hum⟩ := neg_abs_le _
      have h2 : (β t : ℝ) * (-(|P.exponent t ⟨u, hum⟩|)) ≤
          (β t : ℝ) * P.exponent t ⟨u, hum⟩ :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      have h3 : (β t : ℝ) * |P.exponent t ⟨u, hum⟩| ≤
          (matchesBoundAux P j hj α u : ℝ) * |P.exponent t ⟨u, hum⟩| :=
        mul_le_mul_of_nonneg_right hβt' (abs_nonneg _)
      linarith
    · have hpos : 0 < P.exponent t ⟨u, hum⟩ := by
        have hf := flagFirstIndex_pos_local (P.exponent_positive t)
        have hfin : (⟨flagFirstIndex (P.exponent t),
            flagFirstIndex_lt_of_pos_local (P.exponent_positive t)⟩ : Fin m) = ⟨u, hum⟩ :=
          Fin.ext heq
        simpa [hfin] using hf
      have h0 : 0 ≤ (β t : ℝ) * P.exponent t ⟨u, hum⟩ := mul_nonneg (Nat.cast_nonneg _) hpos.le
      have h1 : 0 ≤ (matchesBoundAux P j hj α u : ℝ) * |P.exponent t ⟨u, hum⟩| := by positivity
      linarith
    · have hz : P.exponent t ⟨u, hum⟩ = 0 := flagFirstIndex_zero_of_lt_local hum hgt
      rw [hz]
      simp
  have hsum : ∑ t : Fin P.count, (β t : ℝ) * P.exponent t ⟨u, hum⟩ = α ⟨u, hu⟩ := hβ.2 ⟨u, hu⟩
  have hsplit : (β t₀ : ℝ) * P.exponent t₀ ⟨u, hum⟩ +
      ∑ t ∈ Finset.univ.erase t₀, (β t : ℝ) * P.exponent t ⟨u, hum⟩ = α ⟨u, hu⟩ :=
    (Finset.add_sum_erase Finset.univ (fun t : Fin P.count => (β t : ℝ) * P.exponent t ⟨u, hum⟩)
      (Finset.mem_univ t₀)).trans hsum
  have herase : ∑ t ∈ Finset.univ.erase t₀,
      -((matchesBoundAux P j hj α u : ℝ) * |P.exponent t ⟨u, hum⟩|) ≤
        ∑ t ∈ Finset.univ.erase t₀, (β t : ℝ) * P.exponent t ⟨u, hum⟩ :=
    Finset.sum_le_sum fun t ht => hlow t (Finset.ne_of_mem_erase ht)
  rw [Finset.sum_neg_distrib] at herase
  have hbound_erase : ∑ t ∈ Finset.univ.erase t₀,
      (matchesBoundAux P j hj α u : ℝ) * |P.exponent t ⟨u, hum⟩| ≤
        ∑ t : Fin P.count, (matchesBoundAux P j hj α u : ℝ) * |P.exponent t ⟨u, hum⟩| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun t _ _ => by positivity)
  have hle_abs : α ⟨u, hu⟩ ≤ |α ⟨u, hu⟩| := le_abs_self _
  have hkey : (β t₀ : ℝ) * e ≤
      |α ⟨u, hu⟩| + ∑ t : Fin P.count,
        (matchesBoundAux P j hj α u : ℝ) * |P.exponent t ⟨u, hum⟩| := by
    rw [← he₀]
    linarith
  have hdiv : (β t₀ : ℝ) ≤
      (|α ⟨u, hu⟩| + ∑ t : Fin P.count,
        (matchesBoundAux P j hj α u : ℝ) * |P.exponent t ⟨u, hum⟩|) / e :=
    (le_div_iff₀ he).mpr hkey
  have hceil : β t₀ ≤ ⌈(|α ⟨u, hu⟩| + ∑ t : Fin P.count,
      (matchesBoundAux P j hj α u : ℝ) * |P.exponent t ⟨u, hum⟩|) / e⌉₊ := by
    exact_mod_cast hdiv.trans (Nat.le_ceil _)
  have hsup : ⌈(|α ⟨u, hu⟩| + ∑ t : Fin P.count,
      (matchesBoundAux P j hj α u : ℝ) * |P.exponent t ⟨u, hum⟩|) / e⌉₊ + 1 ≤
        matchesBoundAux P j hj α (u + 1) := by
    simp only [matchesBoundAux, dif_pos hu]
    refine le_trans ?_ (Finset.le_sup (f := fun t : Fin P.count =>
      if flagFirstIndex (P.exponent t) = u then
        max (matchesBoundAux P j hj α u)
          (⌈(|α ⟨u, hu⟩| + ∑ t' : Fin P.count,
            (matchesBoundAux P j hj α u : ℝ) * |P.exponent t' ⟨u, hum⟩|) /
              P.exponent t ⟨u, hum⟩⌉₊ + 1)
      else matchesBoundAux P j hj α u) (Finset.mem_univ t₀))
    rw [if_pos hf₀, he₀]
    exact le_max_right _ _
  omega

/-- The derivative of `ℓ ^ N * ψ` in a direction `w`: `N ℓ^{N-1} ℓ(w) ψ + ℓ^N ∂_w ψ`. -/
private theorem fderiv_pow_mul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ℓ : E →L[ℂ] ℂ) (N : ℕ) (ψ : E → ℂ) {y : E} (hψ : DifferentiableAt ℂ ψ y) (w : E) :
    fderiv ℂ (fun z => ℓ z ^ N * ψ z) y w =
      (N : ℂ) * ℓ y ^ (N - 1) * ℓ w * ψ y + ℓ y ^ N * fderiv ℂ ψ y w := by
  have hp := (ℓ.hasFDerivAt (x := y)).pow N
  have hm : HasFDerivAt (fun z => ℓ z ^ N * ψ z)
      (ℓ y ^ N • fderiv ℂ ψ y + ψ y • ((N • ℓ y ^ (N - 1)) • ℓ)) y :=
    hp.mul hψ.hasFDerivAt
  rw [hm.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    nsmul_eq_mul]
  ring

open Classical in
/-- Directional derivatives of `ℓ ^ N * ψ` of order `K` at a point `y₀` where `ℓ` vanishes vanish
when fewer than `N` of the directions have `ℓ ≠ 0`, for `ψ` analytic on an open set containing `y₀`.
Proof: peel the last direction `w`. Its derivative is `N ℓ^{N-1} ℓ(w) ψ + ℓ^N ∂_w ψ` on the open set,
where the first term is absent when `ℓ(w) = 0`. Induct on the order. -/
private theorem iteratedFDerivWithin_pow_mul_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (ℓ : E →L[ℂ] ℂ) {W : Set E} (hW : IsOpen W) {y₀ : E} (hy₀ : y₀ ∈ W)
    (hℓ₀ : ℓ y₀ = 0) (K : ℕ) :
    ∀ (N : ℕ) (ψ : E → ℂ), AnalyticOnNhd ℂ ψ W → ∀ v : Fin K → E,
      (∑ i : Fin K, (if ℓ (v i) ≠ 0 then (1 : ℕ) else 0)) < N →
        iteratedFDerivWithin ℂ K (fun y => ℓ y ^ N * ψ y) W y₀ v = 0 := by
  induction K with
  | zero =>
    intro N ψ _ v hcount
    have hN : 0 < N := by simpa using hcount
    rw [iteratedFDerivWithin_zero_apply]
    simp [hℓ₀, zero_pow hN.ne']
  | succ K ih =>
    intro N ψ hψ v hcount
    have hℓan : AnalyticOnNhd ℂ (fun y => ℓ y) W := fun y _ => ℓ.analyticAt y
    have hg : AnalyticOnNhd ℂ (fun y => ℓ y ^ N * ψ y) W :=
      fun y hy => ((hℓan y hy).pow N).mul (hψ y hy)
    have hsplit : (∑ i : Fin (K + 1), (if ℓ (v i) ≠ 0 then (1 : ℕ) else 0)) =
        (∑ i : Fin K, (if ℓ (Fin.init v i) ≠ 0 then (1 : ℕ) else 0)) +
          (if ℓ (v (Fin.last K)) ≠ 0 then (1 : ℕ) else 0) :=
      Fin.sum_univ_castSucc _
    have hcnt : (∑ i : Fin K, (if ℓ (Fin.init v i) ≠ 0 then (1 : ℕ) else 0)) +
        (if ℓ (v (Fin.last K)) ≠ 0 then (1 : ℕ) else 0) < N := by
      rw [← hsplit]; exact hcount
    -- The last direction.
    have hderiv : iteratedFDerivWithin ℂ (K + 1) (fun y => ℓ y ^ N * ψ y) W y₀ v =
        iteratedFDerivWithin ℂ K (fun y => fderivWithin ℂ (fun z => ℓ z ^ N * ψ z) W y) W y₀
          (Fin.init v) (v (Fin.last K)) :=
      iteratedFDerivWithin_succ_apply_right hW.uniqueDiffOn hy₀ v
    have hformula : ∀ y ∈ W, fderivWithin ℂ (fun z => ℓ z ^ N * ψ z) W y (v (Fin.last K)) =
        (N : ℂ) * ℓ y ^ (N - 1) * ℓ (v (Fin.last K)) * ψ y +
          ℓ y ^ N * fderiv ℂ ψ y (v (Fin.last K)) := by
      intro y hy
      rw [fderivWithin_of_isOpen hW hy]
      exact fderiv_pow_mul_apply ℓ N ψ (hψ y hy).differentiableAt _
    have hdc : ContDiffOn ℂ K (fun y => fderivWithin ℂ (fun z => ℓ z ^ N * ψ z) W y) W :=
      (hg.fderiv.contDiffOn_of_completeSpace).congr (fun y hy => fderivWithin_of_isOpen hW hy)
    have hclm : iteratedFDerivWithin ℂ K (fun y => fderivWithin ℂ (fun z => ℓ z ^ N * ψ z) W y)
          W y₀ (Fin.init v) (v (Fin.last K)) =
        iteratedFDerivWithin ℂ K
          (fun y => fderivWithin ℂ (fun z => ℓ z ^ N * ψ z) W y (v (Fin.last K))) W y₀
          (Fin.init v) :=
      (iteratedFDerivWithin_clm_apply_const_apply hW.uniqueDiffOn hdc le_rfl hy₀).symm
    rw [hderiv, hclm]
    have hψ2 : AnalyticOnNhd ℂ (fun y => fderiv ℂ ψ y (v (Fin.last K))) W :=
      fun y hy => AnalyticAt.comp ((ContinuousLinearMap.apply ℂ ℂ (v (Fin.last K))).analyticAt
        (fderiv ℂ ψ y)) (hψ.fderiv y hy)
    by_cases hw0 : ℓ (v (Fin.last K)) = 0
    · have hcongr : EqOn (fun y => fderivWithin ℂ (fun z => ℓ z ^ N * ψ z) W y (v (Fin.last K)))
          (fun y => ℓ y ^ N * fderiv ℂ ψ y (v (Fin.last K))) W := by
        intro y hy
        dsimp only
        rw [hformula y hy]
        simp [hw0]
      have hc0 : (if ℓ (v (Fin.last K)) ≠ 0 then (1 : ℕ) else 0) = 0 := by simp [hw0]
      rw [hc0, add_zero] at hcnt
      rw [iteratedFDerivWithin_congr hcongr hy₀ K]
      exact ih N (fun y => fderiv ℂ ψ y (v (Fin.last K))) hψ2 (Fin.init v) hcnt
    · have hc1 : (if ℓ (v (Fin.last K)) ≠ 0 then (1 : ℕ) else 0) = 1 := if_pos hw0
      rw [hc1] at hcnt
      have hψ1 : AnalyticOnNhd ℂ (fun y => (N : ℂ) * ℓ (v (Fin.last K)) * ψ y) W :=
        fun y hy => analyticAt_const.mul (hψ y hy)
      have hT1 : AnalyticOnNhd ℂ (fun y => ℓ y ^ (N - 1) * ((N : ℂ) * ℓ (v (Fin.last K)) * ψ y)) W :=
        fun y hy => ((hℓan y hy).pow (N - 1)).mul (hψ1 y hy)
      have hT2 : AnalyticOnNhd ℂ (fun y => ℓ y ^ N * fderiv ℂ ψ y (v (Fin.last K))) W :=
        fun y hy => ((hℓan y hy).pow N).mul (hψ2 y hy)
      have hcongr : EqOn (fun y => fderivWithin ℂ (fun z => ℓ z ^ N * ψ z) W y (v (Fin.last K)))
          ((fun y => ℓ y ^ (N - 1) * ((N : ℂ) * ℓ (v (Fin.last K)) * ψ y)) +
            (fun y => ℓ y ^ N * fderiv ℂ ψ y (v (Fin.last K)))) W := by
        intro y hy
        dsimp only
        rw [hformula y hy]
        simp only [Pi.add_apply]
        ring
      rw [iteratedFDerivWithin_congr hcongr hy₀ K,
        iteratedFDerivWithin_add_apply (hT1 y₀ hy₀).contDiffAt.contDiffWithinAt
          (hT2 y₀ hy₀).contDiffAt.contDiffWithinAt hW.uniqueDiffOn hy₀,
        ContinuousMultilinearMap.add_apply]
      have h1 : iteratedFDerivWithin ℂ K
          (fun y => ℓ y ^ (N - 1) * ((N : ℂ) * ℓ (v (Fin.last K)) * ψ y)) W y₀ (Fin.init v) = 0 :=
        ih (N - 1) (fun y => (N : ℂ) * ℓ (v (Fin.last K)) * ψ y) hψ1 (Fin.init v) (by omega)
      have h2 : iteratedFDerivWithin ℂ K
          (fun y => ℓ y ^ N * fderiv ℂ ψ y (v (Fin.last K))) W y₀ (Fin.init v) = 0 :=
        ih N (fun y => fderiv ℂ ψ y (v (Fin.last K))) hψ2 (Fin.init v) (by omega)
      rw [h1, h2, zero_add]
/-- The number of entries of a multi-index list equal to a given coordinate is the multi-index entry. -/
private theorem count_multiIndexList {p : ℕ} (β : Fin p → ℕ) (t₀ : Fin p) :
    (multiIndexList β).count t₀ = β t₀ := by
  unfold multiIndexList
  rw [List.count_flatMap, ← Fin.sum_univ_def]
  simp [List.count_replicate, Finset.sum_ite_eq']

/-- Counting the directions of a list whose coordinate `t₀` of the direction is nonzero. -/
private theorem sum_single_ne_zero_eq_count {p : ℕ} (t₀ : Fin p) (L : List (Fin p)) :
    (∑ r : Fin L.length,
        (if (Pi.single (L.get r) (1 : ℂ) : Fin p → ℂ) t₀ ≠ 0 then (1 : ℕ) else 0)) =
      L.count t₀ := by
  induction L with
  | nil => simp
  | cons a L ih =>
    show (∑ r : Fin (L.length + 1),
        (if (Pi.single ((a :: L).get r) (1 : ℂ) : Fin p → ℂ) t₀ ≠ 0 then (1 : ℕ) else 0)) =
          (a :: L).count t₀
    rw [Fin.sum_univ_succ, List.count_cons, ← ih, add_comm]
    congr 1
    have e0 : (a :: L).get 0 = a := rfl
    rw [e0]
    by_cases h : t₀ = a
    · subst h
      simp [Pi.single_apply]
    · simp [Pi.single_apply, h, Ne.symm h]

/-- The Taylor coefficient of `y_{t₀}^N ψ` at a point where the slot `t₀` vanishes is zero when the
multi-index has fewer than `N` units in the slot `t₀`. The derivative induction is
`iteratedFDerivWithin_pow_mul_eq_zero`. -/
private theorem smallTaylorCoeffParam_slot_pow_mul_zero {p : ℕ}
    {W : Set ((Fin p → ℂ) × (ℂ × ComplexSpace n))} (hW : IsOpen W) (t₀ : Fin p) (N : ℕ)
    (ψ : (Fin p → ℂ) × (ℂ × ComplexSpace n) → ℂ) (hψ : AnalyticOnNhd ℂ ψ W)
    {y₀ : (Fin p → ℂ) × (ℂ × ComplexSpace n)} (hy₀ : y₀ ∈ W) (hy₀t : y₀.1 t₀ = 0)
    (β : Fin p → ℕ) (hβ : β t₀ < N) :
    smallTaylorCoeffParam (fun y => y.1 t₀ ^ N * ψ y) y₀ β = 0 := by
  let ℓ : (Fin p → ℂ) × (ℂ × ComplexSpace n) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj t₀).comp (ContinuousLinearMap.fst ℂ (Fin p → ℂ) (ℂ × ComplexSpace n))
  have hℓ : ∀ y : (Fin p → ℂ) × (ℂ × ComplexSpace n), ℓ y = y.1 t₀ := fun y => rfl
  have hℓ₀ : ℓ y₀ = 0 := (hℓ y₀).trans hy₀t
  have hcount : (∑ r : Fin (multiIndexList β).length,
      (if ℓ ((Pi.single ((multiIndexList β).get r) (1 : ℂ) : Fin p → ℂ),
          (0 : ℂ × ComplexSpace n)) ≠ 0 then (1 : ℕ) else 0)) < N := by
    have h1 : (∑ r : Fin (multiIndexList β).length,
        (if ℓ ((Pi.single ((multiIndexList β).get r) (1 : ℂ) : Fin p → ℂ),
            (0 : ℂ × ComplexSpace n)) ≠ 0 then (1 : ℕ) else 0)) =
          (multiIndexList β).count t₀ := by
      rw [← sum_single_ne_zero_eq_count t₀ (multiIndexList β)]
      apply Finset.sum_congr rfl
      intro r _
      rw [hℓ]
    rw [h1, count_multiIndexList]
    exact hβ
  have hzero := iteratedFDerivWithin_pow_mul_eq_zero ℓ hW hy₀ hℓ₀ (multiIndexList β).length N ψ hψ
    (fun r : Fin (multiIndexList β).length =>
      ((Pi.single ((multiIndexList β).get r) (1 : ℂ) : Fin p → ℂ), (0 : ℂ × ComplexSpace n)))
    hcount
  have key : iteratedFDeriv ℂ (multiIndexList β).length (fun y => y.1 t₀ ^ N * ψ y) y₀
      (fun r : Fin (multiIndexList β).length =>
        ((Pi.single ((multiIndexList β).get r) (1 : ℂ) : Fin p → ℂ), (0 : ℂ × ComplexSpace n))) =
      0 := by
    rw [← iteratedFDerivWithin_of_isOpen (f := fun y => y.1 t₀ ^ N * ψ y)
      (multiIndexList β).length hW hy₀]
    exact hzero
  unfold smallTaylorCoeffParam
  rw [key, zero_div]

/-- The Taylor coefficients of a finite sum of functions, each analytic at the point, are the sums of
the coefficients. -/
private theorem smallTaylorCoeffParam_finset_sum {p : ℕ} {ι : Type*} (s : Finset ι)
    (h : ι → (Fin p → ℂ) × (ℂ × ComplexSpace n) → ℂ)
    (y₀ : (Fin p → ℂ) × (ℂ × ComplexSpace n)) (hs : ∀ i ∈ s, AnalyticAt ℂ (h i) y₀)
    (β : Fin p → ℕ) :
    smallTaylorCoeffParam (fun y => ∑ i ∈ s, h i y) y₀ β =
      ∑ i ∈ s, smallTaylorCoeffParam (h i) y₀ β := by
  have hsum := iteratedFDeriv_fun_sum_apply (𝕜 := ℂ) (f := h) (u := s)
    (n := (multiIndexList β).length) (x := y₀) (fun i hi => (hs i hi).contDiffAt)
  unfold smallTaylorCoeffParam
  rw [hsum, ContinuousMultilinearMap.sum_apply, Finset.sum_div]

/-- A positive multiple of an exponent has the same first index. -/
private theorem flagFirstIndex_inv_smul_eq {d : ℕ} (hd : 0 < d) (ν : Space m)
    (hpos : 0 < exponentOfCoordinates m ((1 / (d : ℝ)) • ν)) :
    flagFirstIndex ν = flagFirstIndex ((1 / (d : ℝ)) • ν) := by
  have h := (smul_pos_of_pos_local (c := (d : ℝ)) (Nat.cast_pos.mpr hd) hpos).2
  have hν : (d : ℝ) • ((1 / (d : ℝ)) • ν) = ν := by
    rw [smul_smul, mul_one_div_cancel (Nat.cast_pos.mpr hd).ne', one_smul]
  rw [hν] at h
  exact h

/-- An exponent whose first index is `u` is positive at the coordinate `u`. -/
private theorem exponent_pos_at_firstIndex {E : FlagChartExtension D} (P : FlagPresentation E)
    (t : Fin P.count) {u : ℕ} (hu : u < m) (h : flagFirstIndex (P.exponent t) = u) :
    0 < P.exponent t ⟨u, hu⟩ := by
  have hf := flagFirstIndex_pos_local (P.exponent_positive t)
  have hfin : (⟨flagFirstIndex (P.exponent t),
      flagFirstIndex_lt_of_pos_local (P.exponent_positive t)⟩ : Fin m) = ⟨u, hu⟩ :=
    Fin.ext h
  simpa [hfin] using hf

/-- The inverse of `1 + θ_Q` is analytic on the wide room. -/
private theorem analyticAt_inv_one_add_thetaQ (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)}
    (hy : (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G) :
    AnalyticAt ℂ (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) =>
      (1 + additiveThetaQ hmodel G (z.1, z.2.2))⁻¹) y := by
  have haθ := analyticAt_comp_of (analyticAt_proj1_22_local y)
    (analyticAt_additiveThetaQ hmodel X G hy.1)
  have hne : 1 + additiveThetaQ hmodel G (y.1, y.2.2) ≠ 0 :=
    Complex.slitPlane_ne_zero (slitPlane_one_add_of_norm_lt_half (lt_trans hy.2.1 (by norm_num)))
  exact (analyticAt_const.add haθ).inv hne

/-- The inverse of `1 + θ_q` is analytic on the wide room. -/
private theorem analyticAt_inv_one_add_thetaInner (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)}
    (hy : (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G) :
    AnalyticAt ℂ (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) =>
      (1 + additiveThetaInner G (z.1, z.2.2))⁻¹) y := by
  have haθ := analyticAt_comp_of (analyticAt_proj1_22_local y)
    (analyticAt_additiveThetaInner X G hy.1)
  have hne : 1 + additiveThetaInner G (y.1, y.2.2) ≠ 0 :=
    Complex.slitPlane_ne_zero (slitPlane_one_add_of_norm_lt_half (lt_trans hy.2.2.1 (by norm_num)))
  exact (analyticAt_const.add haθ).inv hne

/-- One term of the formal inner series with the orders `jQ` and `jq`, including the prefactor. -/
private def truncFormalTerm (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount) (word : List (Fin a)) (sign : Bool)
    (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp : ℕ) (jQ jq : ℕ)
    (y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)) : ℂ :=
  largePrefactorUnit hmodel X G r0 π uExp vExp (y.1, y.2.2) *
    (chargeSeries (fun κ => X.formal word sign n' π jQ jq κ (chartBoundedOrd G y.2.2))
      (additiveSmallArgs hmodel X G (y.1, y.2.2)) *
      invClockQ hmodel X G (y.1, y.2.2) ^ jQ * invClockInner X G (y.1, y.2.2) ^ jq)

/-- The formal inner function is the finite sum of its terms over the square of the truncation order. -/
private theorem additiveFormalInner_eq_sum (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (r0 : Fin G.primaryCount) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp B : ℕ) :
    additiveFormalInner hmodel X G r0 word sign n' π uExp vExp B =
      fun y => ∑ q ∈ Finset.range B ×ˢ Finset.range B,
        truncFormalTerm hmodel X G r0 word sign n' π uExp vExp q.1 q.2 y := by
  funext y
  unfold additiveFormalInner truncFormalTerm
  simp only [Finset.sum_product, Finset.mul_sum]

/-- Truncating a sum of terms `F a b`, each of the form `y_{t₁}^{d a} φ = y_{t₂}^{d b} φ'` with analytic
`φ`, does not change the Taylor coefficient at `β` when both slots of `β` are below the lower order. -/
private theorem smallTaylorCoeffParam_truncation_sum {p : ℕ}
    (W : Set ((Fin p → ℂ) × (ℂ × ComplexSpace n))) (hW : IsOpen W)
    {y₀ : (Fin p → ℂ) × (ℂ × ComplexSpace n)} (hy₀ : y₀ ∈ W)
    (F : ℕ → ℕ → (Fin p → ℂ) × (ℂ × ComplexSpace n) → ℂ)
    (hF : ∀ a b, AnalyticOnNhd ℂ (F a b) W)
    (t₁ t₂ : Fin p) (d : ℕ) (hd : 0 < d) (h₁ : y₀.1 t₁ = 0) (h₂ : y₀.1 t₂ = 0)
    (hfac₁ : ∀ a b, ∃ φ : (Fin p → ℂ) × (ℂ × ComplexSpace n) → ℂ, AnalyticOnNhd ℂ φ W ∧
      ∀ y, F a b y = y.1 t₁ ^ (d * a) * φ y)
    (hfac₂ : ∀ a b, ∃ φ : (Fin p → ℂ) × (ℂ × ComplexSpace n) → ℂ, AnalyticOnNhd ℂ φ W ∧
      ∀ y, F a b y = y.1 t₂ ^ (d * b) * φ y)
    (B₀ B' : ℕ) (hB : B₀ ≤ B') (β : Fin p → ℕ) (hβ₁ : β t₁ < B₀) (hβ₂ : β t₂ < B₀) :
    smallTaylorCoeffParam (fun y => ∑ q ∈ Finset.range B' ×ˢ Finset.range B', F q.1 q.2 y) y₀ β =
      smallTaylorCoeffParam (fun y => ∑ q ∈ Finset.range B₀ ×ˢ Finset.range B₀, F q.1 q.2 y) y₀ β := by
  have e1 := smallTaylorCoeffParam_finset_sum (Finset.range B' ×ˢ Finset.range B')
    (fun q => F q.1 q.2) y₀ (fun q _ => hF q.1 q.2 y₀ hy₀) β
  have e2 := smallTaylorCoeffParam_finset_sum (Finset.range B₀ ×ˢ Finset.range B₀)
    (fun q => F q.1 q.2) y₀ (fun q _ => hF q.1 q.2 y₀ hy₀) β
  refine (e1.trans ?_).trans e2.symm
  refine (Finset.sum_subset
    (Finset.product_subset_product (Finset.range_mono hB) (Finset.range_mono hB)) ?_).symm
  intro q _ hnot
  show smallTaylorCoeffParam (F q.1 q.2) y₀ β = 0
  have hcase : B₀ ≤ q.1 ∨ B₀ ≤ q.2 := by
    by_contra hc
    push_neg at hc
    apply hnot
    simp only [Finset.mem_product, Finset.mem_range]
    exact hc
  rcases hcase with h | h
  · obtain ⟨φ, hφ, hφeq⟩ := hfac₁ q.1 q.2
    have hfun : F q.1 q.2 = fun y => y.1 t₁ ^ (d * q.1) * φ y := funext hφeq
    rw [hfun]
    exact smallTaylorCoeffParam_slot_pow_mul_zero hW t₁ (d * q.1) φ hφ hy₀ h₁ β
      (lt_of_lt_of_le hβ₁ (h.trans (Nat.le_mul_of_pos_left q.1 hd)))
  · obtain ⟨φ, hφ, hφeq⟩ := hfac₂ q.1 q.2
    have hfun : F q.1 q.2 = fun y => y.1 t₂ ^ (d * q.2) * φ y := funext hφeq
    rw [hfun]
    exact smallTaylorCoeffParam_slot_pow_mul_zero hW t₂ (d * q.2) φ hφ hy₀ h₂ β
      (lt_of_lt_of_le hβ₂ (h.trans (Nat.le_mul_of_pos_left q.2 hd)))

/-- After both first indices `σ(i)` and `σ(l)`, for a primary inner clock, the parameterized extraction
of the double formal kernel does not depend on its truncation order once the order exceeds the degree
bounds of the matched multi-indices at `σ(i)` and at `σ(l)`.

Proof sketch: `additiveFormalInner … B` (`PrefixBallDefs.lean:76`) is `U · Σ_{jQ, jq < B} T_{jQ,jq}`; the two
kernels differ by the terms with `jQ ≥ min B₁ B₂` or `jq ≥ min B₁ B₂`. `invClockQ y = y_{hQ}^d (1 + Θ_Q)^{-1}`
(`PrefixShifts.lean:2668`; `slotHQ m`) and `invClockInner y = y_{hq}^d (1 + Θ_q)^{-1}` (`slotHq m`), so a term with
`jQ ≥ B` is `y_{hQ}^{d jQ} · φ` and one with `jq ≥ B` is `y_{hq}^{d jq} · φ` with `φ` analytic on the wide room
(`1 + Θ ≠ 0` there, `slitPlane_one_add_of_norm_lt_half`; the rest as `analyticAt_additiveFormalInner_wide`,
`Pending/PrefixBallFormal.lean:101`). At the point `((P.pointAt j' x).1, (qFn x, ord x))` both slots vanish
(`hQ` has first index `s`, `hq` first index `σ(l)`, both `< j'`: early), and a closed polydisc of some radius
`r > 0` about it stays in the open wide room (`hroom`, `isOpen_additiveGeomRoom_aux`). Every matched `β`
(`mem_matchingFinset_iff`) has `β hQ < matchesBoundAux … (s + 1) ≤ B` and `β hq < matchesBoundAux … (σ(l) + 1)
≤ B` (`sum_matched_lt_matchesBoundAux`, `MatchSum.lean`, with `S := {slotHQ m}` resp. `{slotHq m}`: exponent
`(1/d) F_i`, first index `s`, resp. `(1/d) F_l`, first index `σ(l)`; `additiveGeomScalarExp` idx `0`, `2`), so
`β hQ < d jQ` resp. `β hq < d jq` and `smallTaylorCoeffParam_slot_pow_mul_eq_zero` (`TaylorSlotPower.lean`) kills
the differing terms; Taylor coefficients are additive over the finite sum (`iteratedFDeriv_sum` on the open
set). Sum over `matchingFinset` (`paramExtract`). Source: `06-additive.tex:1400–1434`. -/
theorem paramExtract_additiveFormalInner_truncation (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp : ℕ)
    (j' : ℕ) (hj' : j' ≤ m) (hs : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < j')
    (hsl : flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) < j')
    (γ : Space j') (B₁ B₂ : ℕ)
    (h₁ : matchesBoundAux (additiveGeomPresentation hmodel X G) j' hj' γ
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1) ≤ B₁ ∧
      matchesBoundAux (additiveGeomPresentation hmodel X G) j' hj' γ
        (flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) + 1) ≤ B₁)
    (h₂ : matchesBoundAux (additiveGeomPresentation hmodel X G) j' hj' γ
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1) ≤ B₂ ∧
      matchesBoundAux (additiveGeomPresentation hmodel X G) j' hj' γ
        (flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) + 1) ≤ B₂)
    (qFn : ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k))
    (hroom : (((additiveGeomPresentation hmodel X G).pointAt j' x).1, complexOrdinaryPart x) ∈
      additiveGeomWideRoom hmodel X G) :
    paramExtract (additiveGeomPresentation hmodel X G)
        (additiveFormalInner hmodel X G r0 word sign n' π uExp vExp B₁) qFn j' hj' γ x =
      paramExtract (additiveGeomPresentation hmodel X G)
        (additiveFormalInner hmodel X G r0 word sign n' π uExp vExp B₂) qFn j' hj' γ x := by
  classical
  have hd : 0 < X.denominator := X.denominator_pos
  have hpos : 0 < (additiveGeomPresentation hmodel X G).count := by
    show 0 < 5 + 6 * m
    omega
  -- The wide room, as a set of the full product space, is open.
  have hWopen : IsOpen {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) |
      (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G} :=
    (isOpen_additiveGeomRoom_aux hmodel X G (1 / 8) X.radius (by norm_num)).preimage
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have hy0W : (((additiveGeomPresentation hmodel X G).pointAt j' x).1,
      (qFn x, complexOrdinaryPart x)) ∈
      {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) |
        (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G} :=
    hroom
  -- The exponents of the two slots, and their first indices.
  have hexpQ : (additiveGeomPresentation hmodel X G).exponent (slotHQ m) =
      (1 / (X.denominator : ℝ)) • F.coefficient (additiveOuterLeadNode hmodel G) := rfl
  have hexpq : (additiveGeomPresentation hmodel X G).exponent (slotHq m) =
      (1 / (X.denominator : ℝ)) • F.coefficient (primaryLead (G.primary r0)) := by
    show additiveGeomExponent hmodel X G (slotHq m) = _
    unfold additiveGeomExponent
    simp [slotHq, additiveGeomScalarExp, hc]
  have hfQ : flagFirstIndex ((additiveGeomPresentation hmodel X G).exponent (slotHQ m)) =
      flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) := by
    have hp := (additiveGeomPresentation hmodel X G).exponent_positive (slotHQ m)
    rw [hexpQ] at hp ⊢
    exact (flagFirstIndex_inv_smul_eq hd _ hp).symm
  have hfq : flagFirstIndex ((additiveGeomPresentation hmodel X G).exponent (slotHq m)) =
      flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) := by
    have hp := (additiveGeomPresentation hmodel X G).exponent_positive (slotHq m)
    rw [hexpq] at hp ⊢
    exact (flagFirstIndex_inv_smul_eq hd _ hp).symm
  have hsm : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < m :=
    lt_of_lt_of_le hs hj'
  have hsml : flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) < m :=
    lt_of_lt_of_le hsl hj'
  -- Matched multi-indices are below the truncation order in both slots.
  have hbQ : ∀ β ∈ matchingFinset (additiveGeomPresentation hmodel X G) j' hj' γ,
      β (slotHQ m) < min B₁ B₂ := by
    intro β hβ
    have hM := (mem_matchingFinset_iff _ j' hj' γ hpos β).mp hβ
    have he := exponent_pos_at_firstIndex (additiveGeomPresentation hmodel X G) (slotHQ m) hsm hfQ
    have hlt := matched_single_lt_matchesBoundAux (additiveGeomPresentation hmodel X G) hpos j' hj' γ
      hM _ hs (slotHQ m) _ he hfQ rfl
    exact lt_min (lt_of_lt_of_le hlt h₁.1) (lt_of_lt_of_le hlt h₂.1)
  have hbq : ∀ β ∈ matchingFinset (additiveGeomPresentation hmodel X G) j' hj' γ,
      β (slotHq m) < min B₁ B₂ := by
    intro β hβ
    have hM := (mem_matchingFinset_iff _ j' hj' γ hpos β).mp hβ
    have he := exponent_pos_at_firstIndex (additiveGeomPresentation hmodel X G) (slotHq m) hsml hfq
    have hlt := matched_single_lt_matchesBoundAux (additiveGeomPresentation hmodel X G) hpos j' hj' γ
      hM _ hsl (slotHq m) _ he hfq rfl
    exact lt_min (lt_of_lt_of_le hlt h₁.2) (lt_of_lt_of_le hlt h₂.2)
  -- Both slots are early, so they vanish at the base point.
  have hEQ : (additiveGeomPresentation hmodel X G).Early j' (slotHQ m) := by
    show flagFirstIndex ((additiveGeomPresentation hmodel X G).exponent (slotHQ m)) < j'
    rw [hfQ]
    exact hs
  have hEq : (additiveGeomPresentation hmodel X G).Early j' (slotHq m) := by
    show flagFirstIndex ((additiveGeomPresentation hmodel X G).exponent (slotHq m)) < j'
    rw [hfq]
    exact hsl
  have hzQ : ((additiveGeomPresentation hmodel X G).pointAt j' x).1 (slotHQ m) = 0 := by
    simp [FlagPresentation.pointAt, hEQ]
  have hzq : ((additiveGeomPresentation hmodel X G).pointAt j' x).1 (slotHq m) = 0 := by
    simp [FlagPresentation.pointAt, hEq]
  -- Analyticity and the slot factorizations of the terms.
  have hF : ∀ jQ jq : ℕ, AnalyticOnNhd ℂ (fun y => truncFormalTerm hmodel X G r0 word sign n' π
      uExp vExp jQ jq y) {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) |
        (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G} := by
    intro jQ jq y hy
    unfold truncFormalTerm
    exact (analyticAt_largePrefactorUnit hmodel X G r0 π uExp vExp hy).mul
      ((((analyticOnNhd_formalSeries hmodel X G word sign n' π jQ jq) y hy).mul
        ((analyticAt_invClockQ hmodel X G hy).pow jQ)).mul
        ((analyticAt_invClockInner hmodel X G hy).pow jq))
  have hfac₁ : ∀ jQ jq : ℕ, ∃ φ : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) → ℂ,
      AnalyticOnNhd ℂ φ {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) |
        (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G} ∧
        ∀ y, truncFormalTerm hmodel X G r0 word sign n' π uExp vExp jQ jq y =
          y.1 (slotHQ m) ^ (X.denominator * jQ) * φ y := by
    intro jQ jq
    refine ⟨fun y => largePrefactorUnit hmodel X G r0 π uExp vExp (y.1, y.2.2) *
        (chargeSeries (fun κ => X.formal word sign n' π jQ jq κ (chartBoundedOrd G y.2.2))
          (additiveSmallArgs hmodel X G (y.1, y.2.2)) *
          ((1 + additiveThetaQ hmodel G (y.1, y.2.2))⁻¹) ^ jQ *
          invClockInner X G (y.1, y.2.2) ^ jq), ?_, ?_⟩
    · intro y hy
      exact (analyticAt_largePrefactorUnit hmodel X G r0 π uExp vExp hy).mul
        ((((analyticOnNhd_formalSeries hmodel X G word sign n' π jQ jq) y hy).mul
          ((analyticAt_inv_one_add_thetaQ hmodel X G hy).pow jQ)).mul
          ((analyticAt_invClockInner hmodel X G hy).pow jq))
    · intro y
      unfold truncFormalTerm invClockQ
      dsimp only
      rw [mul_pow, ← pow_mul]
      ring
  have hfac₂ : ∀ jQ jq : ℕ, ∃ φ : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) → ℂ,
      AnalyticOnNhd ℂ φ {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) |
        (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G} ∧
        ∀ y, truncFormalTerm hmodel X G r0 word sign n' π uExp vExp jQ jq y =
          y.1 (slotHq m) ^ (X.denominator * jq) * φ y := by
    intro jQ jq
    refine ⟨fun y => largePrefactorUnit hmodel X G r0 π uExp vExp (y.1, y.2.2) *
        (chargeSeries (fun κ => X.formal word sign n' π jQ jq κ (chartBoundedOrd G y.2.2))
          (additiveSmallArgs hmodel X G (y.1, y.2.2)) *
          invClockQ hmodel X G (y.1, y.2.2) ^ jQ *
          ((1 + additiveThetaInner G (y.1, y.2.2))⁻¹) ^ jq), ?_, ?_⟩
    · intro y hy
      exact (analyticAt_largePrefactorUnit hmodel X G r0 π uExp vExp hy).mul
        ((((analyticOnNhd_formalSeries hmodel X G word sign n' π jQ jq) y hy).mul
          ((analyticAt_invClockQ hmodel X G hy).pow jQ)).mul
          ((analyticAt_inv_one_add_thetaInner hmodel X G hy).pow jq))
    · intro y
      unfold truncFormalTerm invClockInner
      dsimp only
      rw [mul_pow, ← pow_mul]
      ring
  -- The truncation lemma, applied at the orders `min B₁ B₂ ≤ B`.
  have hcore : ∀ B' : ℕ, min B₁ B₂ ≤ B' → ∀ β : Fin (5 + 6 * m) → ℕ,
      β (slotHQ m) < min B₁ B₂ → β (slotHq m) < min B₁ B₂ →
      smallTaylorCoeffParam (fun y => ∑ q ∈ Finset.range B' ×ˢ Finset.range B',
          truncFormalTerm hmodel X G r0 word sign n' π uExp vExp q.1 q.2 y)
        ((((additiveGeomPresentation hmodel X G).pointAt j' x).1),
          (qFn x, complexOrdinaryPart x)) β =
      smallTaylorCoeffParam (fun y => ∑ q ∈ Finset.range (min B₁ B₂) ×ˢ Finset.range (min B₁ B₂),
          truncFormalTerm hmodel X G r0 word sign n' π uExp vExp q.1 q.2 y)
        ((((additiveGeomPresentation hmodel X G).pointAt j' x).1),
          (qFn x, complexOrdinaryPart x)) β := by
    intro B' hB β h₁' h₂'
    exact smallTaylorCoeffParam_truncation_sum _ hWopen hy0W
      (fun jQ jq => truncFormalTerm hmodel X G r0 word sign n' π uExp vExp jQ jq) hF
      (slotHQ m) (slotHq m) X.denominator hd hzQ hzq hfac₁ hfac₂ (min B₁ B₂) B' hB β h₁' h₂'
  have key : ∀ β ∈ matchingFinset (additiveGeomPresentation hmodel X G) j' hj' γ,
      smallTaylorCoeffParam (additiveFormalInner hmodel X G r0 word sign n' π uExp vExp B₁)
        ((((additiveGeomPresentation hmodel X G).pointAt j' x).1),
          (qFn x, complexOrdinaryPart x)) β =
      smallTaylorCoeffParam (additiveFormalInner hmodel X G r0 word sign n' π uExp vExp B₂)
        ((((additiveGeomPresentation hmodel X G).pointAt j' x).1),
          (qFn x, complexOrdinaryPart x)) β := by
    intro β hβ
    rw [additiveFormalInner_eq_sum hmodel X G r0 word sign n' π uExp vExp B₁,
      additiveFormalInner_eq_sum hmodel X G r0 word sign n' π uExp vExp B₂]
    exact (hcore B₁ (min_le_left _ _) β (hbQ β hβ) (hbq β hβ)).trans
      (hcore B₂ (min_le_right _ _) β (hbQ β hβ) (hbq β hβ)).symm
  unfold paramExtract
  refine Finset.sum_congr rfl fun β hβ => ?_
  congr 1
  exact key β hβ

end Hilbert16.AdditiveA
