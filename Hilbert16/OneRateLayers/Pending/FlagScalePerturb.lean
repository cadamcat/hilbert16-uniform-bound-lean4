import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
/-!
# Perturbation of the triangular scale system on the later nodes
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint

variable {m k : ℕ}

/-- A free node of the scale system takes the free coordinate. -/
private theorem scalePerturb_step_free (F : FlagSignature m k) (B : ComplexSpace m)
    (X : ComplexSpace k) (Z : Fin m → ℂ) {i : Fin m} (h : i ∈ Set.range F.freeNode) :
    flagScaleStep F B X Z i = X (Classical.choose h) := by
  simp only [flagScaleStep]
  rw [dif_pos h]

/-- A dependent node of the scale system is the exponential of its row. -/
private theorem scalePerturb_step_dep (F : FlagSignature m k) (B : ComplexSpace m)
    (X : ComplexSpace k) (Z : Fin m → ℂ) {i : Fin m} (h : i ∉ Set.range F.freeNode) :
    flagScaleStep F B X Z i = Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z j + B i) := by
  simp only [flagScaleStep]
  rw [dif_neg h]

/-- After `r` steps, the nodes `i` with `m ≤ i + r` no longer depend on the start vector. -/
private theorem scalePerturb_iter_indep (F : FlagSignature m k) (B : ComplexSpace m)
    (X : ComplexSpace k) (r : ℕ) : ∀ (Y Y' : Fin m → ℂ) (i : Fin m), m ≤ i.val + r →
      (flagScaleStep F B X)^[r] Y i = (flagScaleStep F B X)^[r] Y' i := by
  induction r with
  | zero =>
    intro Y Y' i hi
    exact absurd hi (by have := i.isLt; omega)
  | succ r ih =>
    intro Y Y' i hi
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    by_cases h : i ∈ Set.range F.freeNode
    · rw [scalePerturb_step_free F B X _ h, scalePerturb_step_free F B X _ h]
    · rw [scalePerturb_step_dep F B X _ h, scalePerturb_step_dep F B X _ h]
      congr 2
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i < j
      · have hij' : i.val < j.val := hij
        rw [ih Y Y' j (by omega)]
      · rw [F.triangular i j (not_lt.mp hij)]
        simp

/-- The triangular scale vector is a fixed point of its own step. -/
private theorem scalePerturb_fixed (F : FlagSignature m k) (B : ComplexSpace m)
    (X : ComplexSpace k) :
    flagScaleStep F B X (flagScaleVector F B X) = flagScaleVector F B X := by
  show flagScaleStep F B X ((flagScaleStep F B X)^[m] 0) = (flagScaleStep F B X)^[m] 0
  have h1 : (flagScaleStep F B X)^[m + 1] 0 = (flagScaleStep F B X)^[m] (flagScaleStep F B X 0) :=
    Function.iterate_succ_apply _ _ _
  have h2 : (flagScaleStep F B X)^[m + 1] 0 =
      flagScaleStep F B X ((flagScaleStep F B X)^[m] 0) :=
    Function.iterate_succ_apply' _ _ _
  have h3 : (flagScaleStep F B X)^[m] (flagScaleStep F B X 0) = (flagScaleStep F B X)^[m] 0 := by
    funext i
    exact scalePerturb_iter_indep F B X m _ _ i (by omega)
  rw [← h2, h1, h3]

/-- A free node of the scale vector is the free coordinate. -/
private theorem scalePerturb_vector_free (F : FlagSignature m k) (B : ComplexSpace m)
    (X : ComplexSpace k) (c : Fin k) :
    flagScaleVector F B X (F.freeNode c) = X c := by
  have hmem : F.freeNode c ∈ Set.range F.freeNode := ⟨c, rfl⟩
  calc flagScaleVector F B X (F.freeNode c)
      = flagScaleStep F B X (flagScaleVector F B X) (F.freeNode c) :=
        (congrFun (scalePerturb_fixed F B X) (F.freeNode c)).symm
    _ = X (Classical.choose hmem) := scalePerturb_step_free F B X _ hmem
    _ = X c := congrArg X (F.freeNode.injective (Classical.choose_spec hmem))

/- Proof sketch. Write `Z := flagScaleVector F B X`, `Z' := flagScaleVector F B' X'`, `Sc := ∑ i, ∑ l, |F.coefficient i l|`, `Q := 4 * (1 + Sc) * W ≥ 1`. First (own lemma) the fixed-point identity: `flagScaleVector F B X = flagScaleStep F B X (flagScaleVector F B X)`, by `F.triangular` (the step at node `i` reads only nodes `> i`): the `r`-th iterate from `0` is stable at nodes `i ≥ m - r`, so iterates `m` and `m + 1` agree. Then prove by strong downward induction on `l.val` (from `m - 1`) that for `j ≤ l`: `‖Z' l - Z l‖ ≤ δ * Q ^ (m - 1 - l.val)`. Free node `l = F.freeNode l'`: `Z l = X l'`, `Z' l = X' l'` (`flagScaleStep`, `Classical.choose` of the range membership equals `l'` by injectivity of `F.freeNode`), bound `δ ≤ δ Q^…`. Dependent node: `Z' l - Z l = Z l * (exp Δ - 1)` with `Δ = ∑ l', c l l' (Z' l' - Z l') + (B' l - B l)`; terms with `l' ≤ l` vanish (`F.triangular`), the others have `l' > l ≥ j`, so `‖Δ‖ ≤ Sc δ Q^(m-2-l) + δ ≤ (1 + Sc) δ Q^m ≤ 1` (`hsmall`, `Q ≥ 1 + Sc`); `‖exp Δ - 1‖ ≤ 2 ‖Δ‖` for `‖Δ‖ ≤ 1` (`Complex.norm_exp_sub_one_le`); so `‖Z' l - Z l‖ ≤ 2 W (1 + Sc) δ Q^(m-2-l) ≤ δ Q^(m-1-l)`. Finally `Q^(m-1-l) ≤ Q^m`. -/
/-- If the scales of the nodes from `j` on are bounded by `W ≥ 1` and the backgrounds and the free coordinates of those nodes move by at most `δ` with `δ (4 (1 + ∑|c|) W)^m ≤ 1`, then those scales move by at most `δ (4 (1 + ∑|c|) W)^m`. -/
theorem flagScaleVector_perturb (F : FlagSignature m k) (j : Fin m) {B B' : ComplexSpace m}
    {X X' : ComplexSpace k} {W δ : ℝ} (hW : 1 ≤ W) (hδ : 0 ≤ δ)
    (hZ : ∀ l, j ≤ l → ‖flagScaleVector F B X l‖ ≤ W)
    (hB : ∀ l, ‖B' l - B l‖ ≤ δ) (hX : ∀ l, j ≤ F.freeNode l → ‖X' l - X l‖ ≤ δ)
    (hsmall : δ * (4 * (1 + ∑ i, ∑ l, |F.coefficient i l|) * W) ^ m ≤ 1) :
    ∀ l, j ≤ l → ‖flagScaleVector F B' X' l - flagScaleVector F B X l‖ ≤
      δ * (4 * (1 + ∑ i, ∑ l, |F.coefficient i l|) * W) ^ m := by
  have hW0 : 0 ≤ W := by linarith
  obtain ⟨Sc, hSc⟩ : ∃ Sc : ℝ, Sc = ∑ i, ∑ l, |F.coefficient i l| := ⟨_, rfl⟩
  rw [← hSc] at hsmall ⊢
  have hSc0 : 0 ≤ Sc := by
    rw [hSc]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  have hrow : ∀ i : Fin m, ∑ l, |F.coefficient i l| ≤ Sc := fun i => by
    rw [hSc]
    exact Finset.single_le_sum (f := fun i => ∑ l, |F.coefficient i l|)
      (fun i _ => Finset.sum_nonneg fun l _ => abs_nonneg _) (Finset.mem_univ i)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 4 * (1 + Sc) * W := ⟨_, rfl⟩
  rw [← hQ] at hsmall ⊢
  have hQ1 : 1 ≤ Q := by
    rw [hQ]; nlinarith [mul_nonneg hSc0 (sub_nonneg.2 hW)]
  have hQSc : 1 + Sc ≤ Q := by
    rw [hQ]; nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 + Sc) (sub_nonneg.2 hW)]
  -- Downward induction: the nodes `l` with `m ≤ l + t` (levels from the last node).
  have key : ∀ t : ℕ, ∀ l : Fin m, m ≤ l.val + t → j ≤ l →
      ‖flagScaleVector F B' X' l - flagScaleVector F B X l‖ ≤ δ * Q ^ (m - 1 - l.val) := by
    intro t
    induction t with
    | zero =>
      intro l hl _
      exact absurd hl (by have := l.isLt; omega)
    | succ t ih =>
      intro l hl hjl
      by_cases hfree : l ∈ Set.range F.freeNode
      · obtain ⟨c, rfl⟩ := hfree
        rw [scalePerturb_vector_free F B X c, scalePerturb_vector_free F B' X' c]
        have hpow : 1 ≤ Q ^ (m - 1 - (F.freeNode c).val) := one_le_pow₀ hQ1
        calc ‖X' c - X c‖ ≤ δ := hX c hjl
          _ = δ * 1 := (mul_one δ).symm
          _ ≤ δ * Q ^ (m - 1 - (F.freeNode c).val) := mul_le_mul_of_nonneg_left hpow hδ
      · obtain ⟨j₀, hlj₀, -, -⟩ := F.leading l hfree
        have hlj₀' : l.val < j₀.val := hlj₀
        have hj₀ := j₀.isLt
        obtain ⟨e, he⟩ : ∃ e : ℕ, m - 1 - l.val = e + 1 := ⟨m - 2 - l.val, by omega⟩
        obtain ⟨P, hP⟩ : ∃ P : ℝ, P = δ * Q ^ e := ⟨_, rfl⟩
        have hP0 : 0 ≤ P := by
          rw [hP]; exact mul_nonneg hδ (pow_nonneg (by linarith) e)
        have hδP : δ ≤ P := by
          rw [hP]; exact le_mul_of_one_le_right hδ (one_le_pow₀ hQ1)
        have hchild : ∀ j' : Fin m, l < j' →
            ‖flagScaleVector F B' X' j' - flagScaleVector F B X j'‖ ≤ P := by
          intro j' hlj'
          have hlj'' : l.val < j'.val := hlj'
          have h1 := ih j' (by omega) (le_trans hjl hlj'.le)
          rw [hP]
          exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ1 (by omega)) hδ)
        have hterm : ∀ j' : Fin m,
            ‖(F.coefficient l j' : ℂ) * (flagScaleVector F B' X' j' - flagScaleVector F B X j')‖
              ≤ |F.coefficient l j'| * P := by
          intro j'
          by_cases hlj' : l < j'
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hchild j' hlj') (abs_nonneg _)
          · rw [F.triangular l j' (not_lt.mp hlj')]
            simp
        obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℂ, Δ = ∑ j', (F.coefficient l j' : ℂ) *
            (flagScaleVector F B' X' j' - flagScaleVector F B X j') + (B' l - B l) :=
          ⟨_, rfl⟩
        have hΔn : ‖Δ‖ ≤ (1 + Sc) * P := by
          have hsum : ‖∑ j', (F.coefficient l j' : ℂ) *
              (flagScaleVector F B' X' j' - flagScaleVector F B X j')‖ ≤ Sc * P := by
            refine (norm_sum_le _ _).trans ?_
            calc ∑ j', ‖(F.coefficient l j' : ℂ) *
                  (flagScaleVector F B' X' j' - flagScaleVector F B X j')‖
                ≤ ∑ j', |F.coefficient l j'| * P := Finset.sum_le_sum fun j' _ => hterm j'
              _ = (∑ j', |F.coefficient l j'|) * P := (Finset.sum_mul _ _ _).symm
              _ ≤ Sc * P := mul_le_mul_of_nonneg_right (hrow l) hP0
          rw [hΔ]
          calc _ ≤ ‖∑ j', (F.coefficient l j' : ℂ) *
                  (flagScaleVector F B' X' j' - flagScaleVector F B X j')‖ + ‖B' l - B l‖ :=
                norm_add_le _ _
            _ ≤ Sc * P + P := add_le_add hsum ((hB l).trans hδP)
            _ = (1 + Sc) * P := by ring
        have hΔ1 : ‖Δ‖ ≤ 1 := by
          have he' : e + 1 ≤ m := by omega
          calc ‖Δ‖ ≤ (1 + Sc) * P := hΔn
            _ ≤ Q * P := mul_le_mul_of_nonneg_right hQSc hP0
            _ = δ * Q ^ (e + 1) := by rw [hP, pow_succ]; ring
            _ ≤ δ * Q ^ m := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ1 he') hδ
            _ ≤ 1 := hsmall
        have hnorm : ‖flagScaleVector F B' X' l - flagScaleVector F B X l‖ ≤ W * (2 * ‖Δ‖) := by
          have hsplit : flagScaleVector F B' X' l = flagScaleVector F B X l * Complex.exp Δ := by
            have hfix' := congrFun (scalePerturb_fixed F B' X') l
            have hfix := congrFun (scalePerturb_fixed F B X) l
            rw [scalePerturb_step_dep F B' X' _ hfree] at hfix'
            rw [scalePerturb_step_dep F B X _ hfree] at hfix
            have hexp : (∑ j', (F.coefficient l j' : ℂ) * flagScaleVector F B' X' j' + B' l)
                = (∑ j', (F.coefficient l j' : ℂ) * flagScaleVector F B X j' + B l) + Δ := by
              rw [hΔ]
              simp only [mul_sub, Finset.sum_sub_distrib]
              ring
            rw [← hfix', ← hfix, hexp, Complex.exp_add]
          rw [hsplit, show flagScaleVector F B X l * Complex.exp Δ - flagScaleVector F B X l
              = flagScaleVector F B X l * (Complex.exp Δ - 1) by ring, norm_mul]
          exact mul_le_mul (hZ l hjl) (Complex.norm_exp_sub_one_le hΔ1) (norm_nonneg _) hW0
        have hfin : W * (2 * ‖Δ‖) ≤ Q * P := by
          have h2 : W * (2 * ‖Δ‖) ≤ W * (2 * ((1 + Sc) * P)) :=
            mul_le_mul_of_nonneg_left (by linarith [hΔn]) hW0
          have h3 : W * (2 * ((1 + Sc) * P)) ≤ Q * P := by
            rw [hQ]
            nlinarith [mul_nonneg (mul_nonneg hW0 (by linarith : (0:ℝ) ≤ 1 + Sc)) hP0]
          linarith
        rw [he, pow_succ]
        calc ‖flagScaleVector F B' X' l - flagScaleVector F B X l‖ ≤ W * (2 * ‖Δ‖) := hnorm
          _ ≤ Q * P := hfin
          _ = δ * (Q ^ e * Q) := by rw [hP]; ring
  intro l hjl
  exact (key m l (by omega) hjl).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ1 (by omega)) hδ)

end Hilbert16.OneRateLayers
