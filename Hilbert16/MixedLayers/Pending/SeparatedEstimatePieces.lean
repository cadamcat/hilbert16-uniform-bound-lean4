import Mathlib.Analysis.Complex.Liouville
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.HomogeneousCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Pending.ContourPieces
import Hilbert16.MixedLayers.SeparatedRecipe
/-!
# Pieces of the separated residue-coefficient estimate
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The partial derivative in the second variable of a function of two complex variables. -/
private def taylorPairPartial (F : ℂ × ℂ → ℂ) : ℂ × ℂ → ℂ := fun p => fderiv ℂ F p (0, 1)

private lemma taylorPairPartial_analyticOnNhd {F : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}
    (hF : AnalyticOnNhd ℂ F U) : AnalyticOnNhd ℂ (taylorPairPartial F) U :=
  (ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ))).comp_analyticOnNhd hF.fderiv

private lemma taylorPairPartial_iterate_analyticOnNhd {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}
    (hf : AnalyticOnNhd ℂ f U) (s : ℕ) : AnalyticOnNhd ℂ (taylorPairPartial^[s] f) U := by
  induction s with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact taylorPairPartial_analyticOnNhd ih

/-- The `s`-th derivative in the second variable is the `s`-fold partial derivative. -/
private lemma taylorIteratedDeriv_eq {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) (s : ℕ) : ∀ w δ : ℂ, (w, δ) ∈ U →
      iteratedDeriv s (fun δ' => f (w, δ')) δ = (taylorPairPartial^[s] f) (w, δ) := by
  induction s with
  | zero =>
    intro w δ _
    rw [iteratedDeriv_zero, Function.iterate_zero]
    rfl
  | succ n ih =>
    intro w δ hmem
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have hopen : IsOpen {δ' : ℂ | (w, δ') ∈ U} :=
      hU.preimage (continuous_const.prodMk continuous_id)
    have hev : iteratedDeriv n (fun δ' => f (w, δ')) =ᶠ[nhds δ]
        (fun δ' => (taylorPairPartial^[n] f) (w, δ')) := by
      filter_upwards [hopen.mem_nhds hmem] with δ' hδ'
      exact ih w δ' hδ'
    rw [hev.deriv_eq]
    have hHd : HasFDerivAt (taylorPairPartial^[n] f)
        (fderiv ℂ (taylorPairPartial^[n] f) (w, δ)) (w, δ) :=
      ((taylorPairPartial_iterate_analyticOnNhd hf n (w, δ) hmem).differentiableAt).hasFDerivAt
    have hline : HasDerivAt (fun δ' : ℂ => (w, δ')) ((0 : ℂ), (1 : ℂ)) δ :=
      (hasDerivAt_const δ w).prodMk (hasDerivAt_id' δ)
    exact (hHd.comp_hasDerivAt δ hline).deriv

/-- Slices `w ↦ H (w, 0)` of an analytic function of two variables are analytic. -/
private lemma taylorSlice_analyticAt {H : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)}
    (hH : AnalyticOnNhd ℂ H U) {w : ℂ} (hw : ((w, (0 : ℂ)) : ℂ × ℂ) ∈ U) :
    AnalyticAt ℂ (fun w' : ℂ => H (w', 0)) w := by
  have hp : AnalyticAt ℂ (fun w' : ℂ => ((w', (0 : ℂ)) : ℂ × ℂ)) w :=
    AnalyticAt.prod analyticAt_id analyticAt_const
  exact AnalyticAt.comp (g := H) (f := fun w' : ℂ => ((w', (0 : ℂ)) : ℂ × ℂ)) (hH _ hw) hp

/- Proof sketch. Write `g(w) := iteratedDeriv s (fun δ => f (w, δ)) 0`. For `‖w‖ ≤ ρ` the one-variable Cauchy estimate
(`Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le` on the circle of radius `ρ` in `δ`; `δ ↦ f (w, δ)` is analytic on
the ball of radius `2ρ`) gives `‖g w‖ ≤ s! M / ρ^s`. The function `g` is analytic on the ball of radius `2ρ`: it is
`s! (2πi)⁻¹ ∮_{|δ| = 3ρ/2} f(w, δ) δ^{-s-1} dδ` (`Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable`, the Cauchy
power series), a circle integral of a function jointly continuous and holomorphic in the parameter `w` (or: `f` has a
two-variable power series at `0` converging on the polydisk, `HasFPowerSeriesOnBall`, and `g` is its partial sum in `δ`). Then
the one-variable Cauchy estimate in `w` on the circle of radius `ρ` gives `‖iteratedDeriv k g 0‖ ≤ k! s! M / ρ^{k+s}`. -/
/-- Cauchy's estimate for the two-variable Taylor coefficients at the origin. -/
theorem norm_taylorCoeffTwo_le {f : ℂ × ℂ → ℂ} {ρ M : ℝ} (hρ : 0 < ρ)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 (2 * ρ))) (hM : ∀ x ∈ Metric.closedBall (0 : ℂ × ℂ) ρ, ‖f x‖ ≤ M)
    (k s : ℕ) : ‖taylorCoeffTwo f k s‖ ≤ M / ρ ^ (k + s) := by
  set U : Set (ℂ × ℂ) := Metric.ball (0 : ℂ × ℂ) (2 * ρ) with hUdef
  have hUo : IsOpen U := Metric.isOpen_ball
  have memU : ∀ w δ : ℂ, ‖w‖ < 2 * ρ → ‖δ‖ < 2 * ρ → ((w, δ) : ℂ × ℂ) ∈ U := by
    intro w δ hw hδ
    rw [hUdef, Metric.mem_ball, dist_zero_right, Prod.norm_def]
    exact max_lt hw hδ
  have hclos : ∀ x ∈ closure (Metric.ball (0 : ℂ) ρ), ‖x‖ ≤ ρ := by
    intro x hx
    rw [closure_ball _ hρ.ne'] at hx
    exact mem_closedBall_zero_iff.1 hx
  -- Cauchy estimate in the second variable, for `‖w‖ ≤ ρ`
  have stepA : ∀ w : ℂ, ‖w‖ ≤ ρ →
      ‖iteratedDeriv s (fun δ => f (w, δ)) 0‖ ≤ (s.factorial : ℝ) * M / ρ ^ s := by
    intro w hw
    refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le s hρ ?_ ?_
    · apply DifferentiableOn.diffContOnCl
      intro δ hδ
      have hδ' := hclos δ hδ
      have hmem : ((w, δ) : ℂ × ℂ) ∈ U := memU w δ (by linarith) (by linarith)
      have hp : AnalyticAt ℂ (fun δ' : ℂ => ((w, δ') : ℂ × ℂ)) δ :=
        AnalyticAt.prod analyticAt_const analyticAt_id
      exact (AnalyticAt.comp (g := f) (f := fun δ' : ℂ => ((w, δ') : ℂ × ℂ)) (hf _ hmem) hp
        ).differentiableAt.differentiableWithinAt
    · intro z hz
      have hz' : ‖z‖ = ρ := mem_sphere_zero_iff_norm.1 hz
      apply hM
      rw [mem_closedBall_zero_iff, Prod.norm_def]
      exact max_le hw hz'.le
  -- the slices `w ↦ ∂_δ^s f(w, 0)` are differentiable on the ball of radius `2ρ`
  have hslice : DifferentiableOn ℂ (fun w : ℂ => iteratedDeriv s (fun δ => f (w, δ)) 0)
      (Metric.ball (0 : ℂ) (2 * ρ)) := by
    have h1 : DifferentiableOn ℂ (fun w : ℂ => (taylorPairPartial^[s] f) (w, 0))
        (Metric.ball (0 : ℂ) (2 * ρ)) := by
      intro w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      exact (taylorSlice_analyticAt (taylorPairPartial_iterate_analyticOnNhd hf s)
        (memU w 0 hw (by rw [norm_zero]; linarith))).differentiableAt.differentiableWithinAt
    apply h1.congr
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact taylorIteratedDeriv_eq hUo hf s w 0 (memU w 0 hw (by rw [norm_zero]; linarith))
  have hDCO : DiffContOnCl ℂ (fun w : ℂ => iteratedDeriv s (fun δ => f (w, δ)) 0)
      (Metric.ball (0 : ℂ) ρ) := by
    apply DifferentiableOn.diffContOnCl
    apply hslice.mono
    rw [closure_ball _ hρ.ne']
    exact Metric.closedBall_subset_ball (by linarith)
  -- Cauchy estimate in the first variable, on the circle of radius `ρ`
  have houter := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hρ hDCO
    (fun z hz => stepA z (le_of_eq (mem_sphere_zero_iff_norm.1 hz)))
  have hk0 : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hs0 : (0 : ℝ) < (s.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos s
  have hρne : ρ ≠ 0 := hρ.ne'
  calc ‖taylorCoeffTwo f k s‖
      = ‖iteratedDeriv k (fun w => iteratedDeriv s (fun δ => f (w, δ)) 0) 0‖ /
          ((k.factorial : ℝ) * (s.factorial : ℝ)) := by
        unfold taylorCoeffTwo
        rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    _ ≤ ((k.factorial : ℝ) * ((s.factorial : ℝ) * M / ρ ^ s) / ρ ^ k) /
          ((k.factorial : ℝ) * (s.factorial : ℝ)) :=
        div_le_div_of_nonneg_right houter (by positivity)
    _ = M / ρ ^ (k + s) := by
        field_simp
        ring

/-- A list sum of values in `{0, 1}` is a natural number. -/
private lemma pairCost_list_sum_nat {α : Type*} (l : List α) (φ : α → ℚ)
    (hφ : ∀ x, φ x = 0 ∨ φ x = 1) : ∃ n : ℕ, (l.map φ).sum = n := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨n, hn⟩ := ih
    rcases hφ x with h | h
    · exact ⟨n, by simp [h, hn]⟩
    · exact ⟨n + 1, by simp [h, hn]; ring⟩

/-- The homogeneous count of a tree at a gap is a natural number. -/
private lemma pairCost_hom_nat {S : MixedSpec} (T : OrderedMixedTree S) (g : Fin (T.eventCount + 1)) :
    ∃ n : ℕ, T.homogeneousCost g = n := by
  have hpar : ∀ parent : Fin T.eventCount,
      ∃ n : ℕ, ((T.children parent).map (fun child => match child with
        | none => if g.val ≤ parent.val then (1 : ℚ) else 0
        | some i => if i.val < g.val ∧ g.val ≤ parent.val then 1 else 0)).sum = (n : ℚ) := by
    intro parent
    apply pairCost_list_sum_nat
    intro x
    rcases x with _ | i <;> dsimp only <;> split_ifs <;> norm_num
  choose m hm using hpar
  refine ⟨(if g.val = T.eventCount then 1 else 0) + ∑ parent, m parent, ?_⟩
  unfold OrderedMixedTree.homogeneousCost
  rw [Nat.cast_add, Nat.cast_sum]
  congr 1
  · split_ifs <;> norm_num
  · exact Finset.sum_congr rfl (fun parent _ => hm parent)

/-- Splitting the left and right gap costs of one flag by the gap position: the cost is linear in
the multiplicities `∑_{p ≥ g} μ_p(left j)` and `∑_{p < g} μ_p(right j)`. -/
private lemma pairCost_split {S : MixedSpec} (T : OrderedMixedTree S) (g : Fin (T.eventCount + 1))
    (flag : Bool) :
    ∑ p, (if g.val ≤ p.val then mixedLeftCost S flag (T.index p)
      else mixedRightCost S flag (T.index p)) =
    ∑ j, (if flag then S.left.slope j else S.left.intercept j) *
        ((∑ p, if g.val ≤ p.val then T.index p (Fin.castAdd S.right.count j) else 0 : ℕ) : ℚ) +
      ∑ j, (if flag then S.right.slope j else S.right.intercept j) *
        ((∑ p, if g.val ≤ p.val then 0 else T.index p (Fin.natAdd S.left.count j) : ℕ) : ℚ) := by
  have e : ∀ p : Fin T.eventCount,
      (if g.val ≤ p.val then mixedLeftCost S flag (T.index p) else mixedRightCost S flag (T.index p)) =
      ∑ j, (if flag then S.left.slope j else S.left.intercept j) *
          (if g.val ≤ p.val then (T.index p (Fin.castAdd S.right.count j) : ℚ) else 0) +
        ∑ j, (if flag then S.right.slope j else S.right.intercept j) *
          (if g.val ≤ p.val then 0 else (T.index p (Fin.natAdd S.left.count j) : ℚ)) := by
    intro p
    unfold mixedLeftCost mixedRightCost
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun p _ => e p), Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    split_ifs <;> simp
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    split_ifs <;> simp

/- Proof sketch. `T.cost g = (∑_j n_j ι_j, ∑_j n_j σ_j + h)` over the left and right rate types `j` (intercept `ι_j`, slope `σ_j`;
`n_j` the sum of the corresponding fast indices of the events on that side of the gap; `h` the homogeneous count when damped,
else `0`), `OrderedMixedTree.cost`, `mixedLeftCost`, `mixedRightCost`. Its main cost is `∑_j n_j rate_j(c₀) + c₀ h` with every
`rate_j(c₀) = ι_j + c₀ σ_j > 0` (`hrates`) and `c₀ > 0`, so main cost `≤ N` forces `n_j ≤ N / min rate` and `h ≤ N / c₀`: the
cost lies in the image of a finite box of multiplicities under a fixed linear map. -/
/-- The rate-weighted sum of multiplicities splits into intercept and slope sums. -/
private lemma pairCost_affine_key {L : ℕ} (c₀ : ℝ) (inter slope : Fin L → ℚ) (nn : Fin L → ℕ) :
    ∑ j, ((inter j : ℝ) + (slope j : ℝ) * c₀) * (nn j : ℝ) =
      ∑ j, (inter j : ℝ) * (nn j : ℝ) + c₀ * ∑ j, (slope j : ℝ) * (nn j : ℝ) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

/-- A bound `r * x ≤ N` with `r > 0` bounds the natural number `x` by `⌊N / r⌋₊`. -/
private lemma pairCost_floor_bound (x : ℕ) (r N : ℝ) (hr : 0 < r) (h : r * (x : ℝ) ≤ N) :
    x ≤ ⌊N / r⌋₊ :=
  Nat.le_floor ((le_div_iff₀ hr).2 (by linarith [mul_comm r (x : ℝ)]))

/-- Below any bound on the main cost only finitely many gap costs occur. -/
theorem mixedCost_finite {S : MixedSpec} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hrates : (∀ j, 0 < S.left.rate c₀ j) ∧ ∀ j, 0 < S.right.rate c₀ j) (N : ℝ) :
    {p : ℚ × ℚ | ∃ (T : OrderedMixedTree S) (g : Fin (T.eventCount + 1)),
      T.cost g = p ∧ mixedMainCost T.cost c₀ g ≤ N}.Finite := by
  obtain ⟨hLr, hRr⟩ := hrates
  let Φ : (Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) × ℕ → ℚ × ℚ := fun x =>
    (∑ j, S.left.intercept j * (x.1 j : ℚ) + ∑ j, S.right.intercept j * (x.2.1 j : ℚ),
      ∑ j, S.left.slope j * (x.1 j : ℚ) + ∑ j, S.right.slope j * (x.2.1 j : ℚ) +
        (if S.damped then (x.2.2 : ℚ) else 0))
  let box : Finset ((Fin S.left.count → ℕ) × (Fin S.right.count → ℕ) × ℕ) :=
    Fintype.piFinset (fun j => Finset.range (⌊N / S.left.rate c₀ j⌋₊ + 1)) ×ˢ
      (Fintype.piFinset (fun j => Finset.range (⌊N / S.right.rate c₀ j⌋₊ + 1)) ×ˢ
        Finset.range (⌊N / c₀⌋₊ + 1))
  refine Set.Finite.subset (box.image Φ).finite_toSet ?_
  rintro p ⟨T, g, rfl, hmain⟩
  obtain ⟨nL, hnL⟩ : ∃ nL : Fin S.left.count → ℕ, ∀ j, nL j =
      ∑ p, if g.val ≤ p.val then T.index p (Fin.castAdd S.right.count j) else 0 :=
    ⟨_, fun j => rfl⟩
  obtain ⟨nR, hnR⟩ : ∃ nR : Fin S.right.count → ℕ, ∀ j, nR j =
      ∑ p, if g.val ≤ p.val then 0 else T.index p (Fin.natAdd S.left.count j) :=
    ⟨_, fun j => rfl⟩
  obtain ⟨h0, hh0⟩ := pairCost_hom_nat T g
  obtain ⟨hw, hhw⟩ : ∃ hw : ℕ, hw = if S.damped then h0 else 0 := ⟨_, rfl⟩
  have hcost : T.cost g = Φ (nL, nR, hw) := by
    have h1 := pairCost_split T g false
    have h2 := pairCost_split T g true
    simp only [Bool.false_eq_true, Bool.true_eq_false, eq_self_iff_true, ↓reduceIte] at h1 h2
    refine Prod.ext ?_ ?_
    · simp only [OrderedMixedTree.cost, Φ]
      rw [h1]
      simp only [hnL, hnR]
    · simp only [OrderedMixedTree.cost, Φ]
      rw [h2, hh0]
      by_cases hd : S.damped <;> simp [hd, hhw, hnL, hnR]
  have hmainR : ∑ j, S.left.rate c₀ j * (nL j : ℝ) + ∑ j, S.right.rate c₀ j * (nR j : ℝ) +
      c₀ * (if S.damped then (hw : ℝ) else 0) ≤ N := by
    have e : mixedMainCost T.cost c₀ g = ∑ j, S.left.rate c₀ j * (nL j : ℝ) +
        ∑ j, S.right.rate c₀ j * (nR j : ℝ) + c₀ * (if S.damped then (hw : ℝ) else 0) := by
      unfold mixedMainCost
      rw [hcost]
      simp only [Φ]
      unfold MixedRateList.rate
      rw [pairCost_affine_key c₀ S.left.intercept S.left.slope nL,
        pairCost_affine_key c₀ S.right.intercept S.right.slope nR]
      push_cast
      by_cases hd : S.damped <;> simp [hd] <;> ring
    rw [← e]
    exact hmain
  have hnonL : ∀ j, 0 ≤ S.left.rate c₀ j * (nL j : ℝ) := fun j =>
    mul_nonneg (hLr j).le (Nat.cast_nonneg _)
  have hnonR : ∀ j, 0 ≤ S.right.rate c₀ j * (nR j : ℝ) := fun j =>
    mul_nonneg (hRr j).le (Nat.cast_nonneg _)
  have hsumR : 0 ≤ ∑ j, S.right.rate c₀ j * (nR j : ℝ) :=
    Finset.sum_nonneg (fun j _ => hnonR j)
  have hsumL : 0 ≤ ∑ j, S.left.rate c₀ j * (nL j : ℝ) :=
    Finset.sum_nonneg (fun j _ => hnonL j)
  have hTH : 0 ≤ c₀ * (if S.damped then (hw : ℝ) else 0) := by
    apply mul_nonneg hc₀.le
    split_ifs <;> positivity
  have hboundL : ∀ j, nL j ≤ ⌊N / S.left.rate c₀ j⌋₊ := by
    intro j
    apply pairCost_floor_bound _ _ _ (hLr j)
    have hle := Finset.single_le_sum (f := fun j' => S.left.rate c₀ j' * (nL j' : ℝ))
      (fun j' _ => hnonL j') (Finset.mem_univ j)
    linarith
  have hboundR : ∀ j, nR j ≤ ⌊N / S.right.rate c₀ j⌋₊ := by
    intro j
    apply pairCost_floor_bound _ _ _ (hRr j)
    have hle := Finset.single_le_sum (f := fun j' => S.right.rate c₀ j' * (nR j' : ℝ))
      (fun j' _ => hnonR j') (Finset.mem_univ j)
    linarith
  have hboundH : hw ≤ ⌊N / c₀⌋₊ := by
    by_cases hd : S.damped
    · apply pairCost_floor_bound _ _ _ hc₀
      rw [if_pos hd] at hmainR
      linarith
    · have hw0 : hw = 0 := by rw [hhw, if_neg hd]
      rw [hw0]
      exact Nat.zero_le _
  refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(nL, nR, hw), ?_, hcost.symm⟩)
  simp only [box, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range]
  exact ⟨fun j => Nat.lt_succ_of_le (hboundL j),
    ⟨fun j => Nat.lt_succ_of_le (hboundR j), Nat.lt_succ_of_le hboundH⟩⟩

/-- Positions within distance `D` of one position of a finite set of positions: there are at most
`2 ⌊D⌋₊ + 1` of them, since they are distinct naturals inside a window of that length. -/
private lemma pairLower_card_le {r : ℕ} (J : Finset (Fin (r + 1))) (a : Fin (r + 1)) (D : ℝ)
    (hJ : ∀ j ∈ J, |((j : ℕ) : ℝ) - ((a : ℕ) : ℝ)| ≤ D) : J.card ≤ 2 * ⌊D⌋₊ + 1 := by
  have hk : D < ((⌊D⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one D
  have hmem : ∀ j ∈ J, (a : ℕ) ≤ (j : ℕ) + ⌊D⌋₊ ∧ (j : ℕ) ≤ (a : ℕ) + ⌊D⌋₊ := by
    intro j hj
    obtain ⟨h1, h2⟩ := abs_le.1 (hJ j hj)
    constructor
    · by_contra hc
      have hc' : (((j : ℕ) + ⌊D⌋₊ + 1 : ℕ) : ℝ) ≤ ((a : ℕ) : ℝ) := by
        exact_mod_cast (by omega : (j : ℕ) + ⌊D⌋₊ + 1 ≤ (a : ℕ))
      push_cast at hc'
      linarith
    · by_contra hc
      have hc' : (((a : ℕ) + ⌊D⌋₊ + 1 : ℕ) : ℝ) ≤ ((j : ℕ) : ℝ) := by
        exact_mod_cast (by omega : (a : ℕ) + ⌊D⌋₊ + 1 ≤ (j : ℕ))
      push_cast at hc'
      linarith
  calc J.card ≤ (Finset.range (2 * ⌊D⌋₊ + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun j : Fin (r + 1) => (j : ℕ) + ⌊D⌋₊ - (a : ℕ)) ?_ ?_
        · intro j hj
          have := hmem j hj
          rw [Finset.mem_coe, Finset.mem_range]
          dsimp only
          omega
        · intro j hj j' hj' hjj
          have h1 := hmem j hj
          have h2 := hmem j' hj'
          simp only at hjj
          exact Fin.ext (by omega)
    _ = 2 * ⌊D⌋₊ + 1 := by simp

/- Proof sketch. Sort the values: if `l` indices have `ν_j ≤ t`, they span `≥ l - 1` positions, so `λ (l - 1) ≤ 2t` (pair
bound with the extreme two); hence the `i`-th smallest value is `≥ λ (i - 1)/2`, and at most `n := ⌊2N/λ⌋₊ + 1` values are
`≤ N`. The factors with `ν_j ≤ N` contribute `≤ max 1 B ^ n`; the others are `≤ A/ν_j` with `ν_j ≥ max N (λ(i-1)/2)` at their sorted
positions `i`, so their product is `≤ (A/N)·(2A/λ)^{r}/(r!/(n!·…))` — precisely `≤ max 1 (A/N) · (max 1 (2A/λ))^{r+1} ·
n^n / r!` using `r! ≤ n^n ∏_{i > n} (i - 1)` (for `i ≤ n`, `i - 1 ≤ n`). Take `K := max 1 (2A/λ)` and `K₂ := max 1 B ^ n ·
max 1 (A/N) · n^n` (the `i = 1` position uses `ν ≥ N`). Induction on `r` with removal of the index of the largest value is a
convenient formalisation. -/
/-- Products of factors decaying like the inverse of values of sorted growth are bounded by `K^{r+1}/r!`. -/
theorem exists_pairLower_prod_bound (lam : ℝ) (hlam : 0 < lam) (A : ℝ) (hA : 0 ≤ A) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ N B : ℝ, 0 < N → ∃ K₂ : ℝ, 0 ≤ K₂ ∧ ∀ (r : ℕ) (ν f : Fin (r + 1) → ℝ),
      (∀ j, 0 ≤ ν j) → (∀ j j' : Fin (r + 1), lam * |(j : ℝ) - (j' : ℝ)| ≤ ν j + ν j') → (∀ j, 0 ≤ f j) →
      (∀ j, N < ν j → f j ≤ A / ν j) → (∀ j, ν j ≤ N → f j ≤ B) →
      ∏ j, f j ≤ K₂ * (K ^ (r + 1) / (r.factorial : ℝ)) := by
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = max 1 (8 * A / lam) := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by rw [hKdef]; exact le_max_left _ _
  have hKA : 8 * A / lam ≤ K := by rw [hKdef]; exact le_max_right _ _
  have hK0 : 0 ≤ K := by linarith
  refine ⟨K, hK1, fun N B hN => ?_⟩
  obtain ⟨n, hndef⟩ : ∃ n : ℕ, n = 2 * ⌊2 * N / lam⌋₊ + 1 := ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = max 1 B := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by rw [hbdef]; exact le_max_left _ _
  have hBb : B ≤ b := by rw [hbdef]; exact le_max_right _ _
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = max (max 1 (A / N)) (b ^ n * (n.factorial : ℝ)) := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by rw [hXdef]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hX0 : 0 ≤ X := by linarith
  have hXA : A / N ≤ X := by rw [hXdef]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hXb : b ^ n * (n.factorial : ℝ) ≤ X := by rw [hXdef]; exact le_max_right _ _
  refine ⟨X, hX0, fun r ν f hν hpair hf hbig hsmall => ?_⟩
  have key : ∀ J : Finset (Fin (r + 1)),
      ∏ j ∈ J, f j ≤ X * K ^ J.card / (J.card.factorial : ℝ) := by
    intro J
    refine Finset.induction_on_max_value ν
      (motive := fun J => ∏ j ∈ J, f j ≤ X * K ^ J.card / (J.card.factorial : ℝ)) J ?_ ?_
    · simp only [Finset.prod_empty, Finset.card_empty, pow_zero, Nat.factorial_zero, Nat.cast_one,
        mul_one, div_one]
      exact hX1
    · intro a s has_na hmax ih
      have hPs : 0 ≤ ∏ j ∈ s, f j := Finset.prod_nonneg (fun j _ => hf j)
      have hc1 : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem has_na
      rcases le_or_gt (ν a) N with hsm | hbg
      · -- small case: every index of `insert a s` has value at most `N`
        have hall : ∀ j ∈ insert a s, ν j ≤ N := by
          intro j hj
          rcases Finset.mem_insert.1 hj with rfl | hj
          · exact hsm
          · exact le_trans (hmax j hj) hsm
        have hcard : (insert a s).card ≤ n := by
          rw [hndef]
          refine pairLower_card_le (insert a s) a (2 * N / lam) (fun j hj => ?_)
          have h1 := hpair j a
          have h2 := hall j hj
          have h3 : |((j : ℕ) : ℝ) - ((a : ℕ) : ℝ)| * lam ≤ 2 * N := by
            linarith [mul_comm lam |((j : ℕ) : ℝ) - ((a : ℕ) : ℝ)|, hall a (Finset.mem_insert_self a s)]
          exact (le_div_iff₀ hlam).2 h3
        have hprod : ∏ j ∈ insert a s, f j ≤ b ^ (insert a s).card := by
          calc ∏ j ∈ insert a s, f j ≤ ∏ j ∈ insert a s, b :=
                Finset.prod_le_prod₀ (fun j _ => hf j)
                  (fun j hj => le_trans (hsmall j (hall j hj)) hBb)
            _ = b ^ (insert a s).card := Finset.prod_const b
        have hpow : b ^ (insert a s).card ≤ b ^ n := pow_le_pow_right₀ hb1 hcard
        have hfac : ((insert a s).card.factorial : ℝ) ≤ (n.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le hcard
        have hcpos : (0 : ℝ) < ((insert a s).card.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_pos _
        have hKc : 1 ≤ K ^ (insert a s).card := one_le_pow₀ hK1
        have hbn : 0 ≤ b ^ n := pow_nonneg (by linarith) _
        rw [le_div_iff₀ hcpos]
        calc (∏ j ∈ insert a s, f j) * ((insert a s).card.factorial : ℝ)
            ≤ b ^ (insert a s).card * ((insert a s).card.factorial : ℝ) :=
              mul_le_mul_of_nonneg_right hprod hcpos.le
          _ ≤ b ^ n * (n.factorial : ℝ) := mul_le_mul hpow hfac hcpos.le hbn
          _ ≤ X := hXb
          _ ≤ X * K ^ (insert a s).card := le_mul_of_one_le_right hX0 hKc
      · -- big case: `ν a > N`, so `f a ≤ A / ν a`
        have hνpos : 0 < ν a := lt_trans hN hbg
        rcases s.eq_empty_or_nonempty with rfl | hsne
        · rw [Finset.prod_insert has_na, Finset.prod_empty, mul_one, hc1, Finset.card_empty]
          have h1 : A / ν a ≤ A / N := div_le_div_of_nonneg_left hA hN hbg.le
          have h2 : f a ≤ X := le_trans (hbig a hbg) (le_trans h1 hXA)
          have h3 : X ≤ X * K := le_mul_of_one_le_right hX0 hK1
          simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
          linarith
        · have hm : 1 ≤ s.card := Finset.card_pos.2 hsne
          have hm' : (1 : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast hm
          have hsub : ∀ j ∈ insert a s, |((j : ℕ) : ℝ) - ((a : ℕ) : ℝ)| ≤ 2 * ν a / lam := by
            intro j hj
            have hνj : ν j ≤ ν a := by
              rcases Finset.mem_insert.1 hj with rfl | hj'
              · exact le_refl _
              · exact hmax j hj'
            have h1 := hpair j a
            have h3 : |((j : ℕ) : ℝ) - ((a : ℕ) : ℝ)| * lam ≤ 2 * ν a := by
              linarith [mul_comm lam |((j : ℕ) : ℝ) - ((a : ℕ) : ℝ)|]
            exact (le_div_iff₀ hlam).2 h3
          have hcard := pairLower_card_le (insert a s) a (2 * ν a / lam) hsub
          have hfl : ((⌊2 * ν a / lam⌋₊ : ℕ) : ℝ) ≤ 2 * ν a / lam :=
            Nat.floor_le (div_nonneg (by linarith) hlam.le)
          have hcardR : ((insert a s).card : ℝ) ≤ 2 * (2 * ν a / lam) + 1 := by
            have h := (Nat.cast_le (α := ℝ)).2 hcard
            push_cast at h
            linarith
          rw [hc1] at hcardR
          have hlm : lam * (s.card : ℝ) ≤ 4 * ν a := by
            have h1 : (s.card : ℝ) ≤ 4 * ν a / lam := by
              have e : 2 * (2 * ν a / lam) = 4 * ν a / lam := by ring
              push_cast at hcardR
              linarith
            rw [le_div_iff₀ hlam] at h1
            linarith [mul_comm lam (s.card : ℝ)]
          have h8 : 8 * A ≤ K * lam := (div_le_iff₀ hlam).1 hKA
          have hm1 : lam * ((s.card : ℝ) + 1) ≤ 8 * ν a := by
            have e : lam * ((s.card : ℝ) + 1) = lam * (s.card : ℝ) + lam := by ring
            have h' := mul_le_mul_of_nonneg_left hm' hlam.le
            linarith
          have hAK : A * ((s.card : ℝ) + 1) ≤ K * ν a := by
            have hmul : lam * (A * ((s.card : ℝ) + 1)) ≤ lam * (K * ν a) := by
              calc lam * (A * ((s.card : ℝ) + 1)) = A * (lam * ((s.card : ℝ) + 1)) := by ring
                _ ≤ A * (8 * ν a) := mul_le_mul_of_nonneg_left hm1 hA
                _ = (8 * A) * ν a := by ring
                _ ≤ (K * lam) * ν a := mul_le_mul_of_nonneg_right h8 hνpos.le
                _ = lam * (K * ν a) := by ring
            exact le_of_mul_le_mul_left hmul hlam
          have hfa2 : f a ≤ K / ((s.card : ℝ) + 1) := by
            calc f a ≤ A / ν a := hbig a hbg
              _ ≤ K / ((s.card : ℝ) + 1) := by
                rw [div_le_div_iff₀ hνpos (by positivity)]
                exact hAK
          rw [Finset.prod_insert has_na, hc1]
          calc f a * ∏ j ∈ s, f j ≤ (K / ((s.card : ℝ) + 1)) * (X * K ^ s.card / (s.card.factorial : ℝ)) :=
                mul_le_mul hfa2 ih hPs (div_nonneg hK0 (by positivity))
            _ = X * K ^ (s.card + 1) / (((s.card + 1).factorial : ℕ) : ℝ) := by
                rw [Nat.factorial_succ]
                push_cast
                have h1 : (s.card.factorial : ℝ) ≠ 0 := by positivity
                have h2 : (s.card : ℝ) + 1 ≠ 0 := by positivity
                field_simp
                ring
  have hfin := key Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at hfin
  have hfac : (r.factorial : ℝ) ≤ ((r + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ r)
  have hrpos : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  calc ∏ j, f j ≤ X * K ^ (r + 1) / ((r + 1).factorial : ℝ) := hfin
    _ ≤ X * K ^ (r + 1) / (r.factorial : ℝ) :=
        div_le_div_of_nonneg_left (mul_nonneg hX0 (pow_nonneg hK0 _)) hrpos hfac
    _ = X * (K ^ (r + 1) / (r.factorial : ℝ)) := by ring

end Hilbert16.MixedLayers
