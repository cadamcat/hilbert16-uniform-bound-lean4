import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.ChargeSeriesNorm
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.LargePrefactorUnitBound
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.FringeRooms
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P1Defs
import Hilbert16.AdditiveA.Pending.PrefixWeightedScale
import Hilbert16.AdditiveA.PrefixBallDefs
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # The inner replacement of the finite-anchor kernels -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A factorial power bound: `r! x^r ≤ t^r` once `r x ≤ t`. -/
private lemma factorial_mul_pow_le_aux (r : ℕ) {x t : ℝ} (hx : 0 ≤ x) (hrx : (r : ℝ) * x ≤ t) :
    (r.factorial : ℝ) * x ^ r ≤ t ^ r := by
  have hf : (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast Nat.factorial_le_pow r
  have ht : 0 ≤ (r : ℝ) * x := mul_nonneg (Nat.cast_nonneg r) hx
  calc (r.factorial : ℝ) * x ^ r ≤ (r : ℝ) ^ r * x ^ r :=
        mul_le_mul_of_nonneg_right hf (pow_nonneg hx r)
    _ = ((r : ℝ) * x) ^ r := (mul_pow _ _ _).symm
    _ ≤ t ^ r := pow_le_pow_left₀ ht hrx r

/-- `(3/4)^J` as an exponential. -/
private lemma three_quarters_pow_aux (J : ℕ) :
    (3 / 4 : ℝ) ^ J = Real.exp (-(J : ℝ) * Real.log (4 / 3)) := by
  have h : (3 / 4 : ℝ) = Real.exp (-Real.log (4 / 3)) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  rw [h, ← Real.exp_nat_mul]
  congr 1
  ring

/-- Geometric sums of `(3/4)^s` over an interval, by induction on the upper end. -/
private lemma three_quarters_geom_Ico_aux (m n : ℕ) :
    ∑ s ∈ Finset.Ico m n, (3 / 4 : ℝ) ^ s ≤ 4 * (3 / 4 : ℝ) ^ m := by
  rcases le_total m n with hmn | hnm
  · have key : ∀ k : ℕ, ∑ s ∈ Finset.Ico m (m + k), (3 / 4 : ℝ) ^ s + 4 * (3 / 4 : ℝ) ^ (m + k)
        ≤ 4 * (3 / 4 : ℝ) ^ m := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [← add_assoc, Finset.sum_Ico_succ_top (by omega : m ≤ m + k)]
        have hx : (3 / 4 : ℝ) ^ (m + k + 1) = 3 / 4 * (3 / 4 : ℝ) ^ (m + k) := by ring
        rw [hx]
        linarith [ih]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have hpos : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ (m + k) := by positivity
    linarith [key k]
  · rw [Finset.Ico_eq_empty_of_le hnm, Finset.sum_empty]
    positivity

/-- Positivity of the proportional inner cutoff. -/
private lemma propInner_pos_aux (X : AdditiveChargeData K model) (word : List (Fin a)) (sign : Bool)
    (n' : ℕ) : 0 < propInner X word sign n' := by
  classical
  unfold propInner
  dsimp only
  refine lt_min (by norm_num) ?_
  rw [Finset.lt_fold_min]
  refine ⟨by norm_num, ?_⟩
  intro t ht
  obtain ⟨π', _, rfl⟩ := Finset.mem_image.mp ht
  exact lt_min (X.inner_formal word sign n' π').choose_spec.choose_spec.2.1
    (div_pos (by norm_num) (mul_pos (by norm_num) (lt_of_lt_of_le one_pos (le_max_left _ _))))

/-- The proportional inner cutoff is below the inner proportion and its fold entry. -/
private lemma propInner_le_fold_aux (X : AdditiveChargeData K model) (word : List (Fin a)) (sign : Bool)
    (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (hπ : π ∈ X.prefactors word sign n') :
    propInner X word sign n' ≤ min (X.inner_formal word sign n' π).choose_spec.choose
      (1 / (8 * max 1 (X.formal_bound word sign n' π).choose)) := by
  classical
  unfold propInner
  dsimp only
  refine (min_le_right _ _).trans ?_
  have hmem : min (X.inner_formal word sign n' π).choose_spec.choose
      (1 / (8 * max 1 (X.formal_bound word sign n' π).choose)) ∈
      (X.prefactors word sign n').image fun π =>
        min (X.inner_formal word sign n' π).choose_spec.choose
          (1 / (8 * max 1 (X.formal_bound word sign n' π).choose)) :=
    Finset.mem_image_of_mem _ hπ
  exact (Finset.fold_min_le _).mpr (Or.inr ⟨_, hmem, le_refl _⟩)

/-- The inner proportion is below the inner proportion bound, and `propInner · G₀ ≤ 1/8`. -/
private lemma propInner_bounds_aux (X : AdditiveChargeData K model) (word : List (Fin a)) (sign : Bool)
    (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (hπ : π ∈ X.prefactors word sign n') :
    propInner X word sign n' ≤ (X.inner_formal word sign n' π).choose_spec.choose ∧
      propInner X word sign n' * (X.formal_bound word sign n' π).choose ≤ 1 / 8 := by
  have hG : 0 < (X.formal_bound word sign n' π).choose := (X.formal_bound word sign n' π).choose_spec.1
  have hle := propInner_le_fold_aux X word sign n' π hπ
  have hQ : propInner X word sign n' ≤ 1 / (8 * max 1 (X.formal_bound word sign n' π).choose) :=
    hle.trans (min_le_right _ _)
  refine ⟨hle.trans (min_le_left _ _), ?_⟩
  have hMpos : 0 < max 1 (X.formal_bound word sign n' π).choose :=
    lt_of_lt_of_le one_pos (le_max_left _ _)
  have hM : (X.formal_bound word sign n' π).choose ≤ max 1 (X.formal_bound word sign n' π).choose :=
    le_max_right _ _
  have hMne : max 1 (X.formal_bound word sign n' π).choose ≠ 0 := hMpos.ne'
  calc propInner X word sign n' * (X.formal_bound word sign n' π).choose
      ≤ 1 / (8 * max 1 (X.formal_bound word sign n' π).choose) *
          (X.formal_bound word sign n' π).choose :=
        mul_le_mul_of_nonneg_right hQ hG.le
    _ ≤ 1 / (8 * max 1 (X.formal_bound word sign n' π).choose) *
          max 1 (X.formal_bound word sign n' π).choose :=
        mul_le_mul_of_nonneg_left hM (div_nonneg zero_le_one (mul_nonneg (by norm_num) hMpos.le))
    _ = 1 / 8 := by rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero (by norm_num) hMne) (by norm_num)]; ring

/-- The outer proportion times the fringe Gevrey constant is at most `1/8`. -/
private lemma propOuter_mul_fringe_aux (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (hπ : π ∈ X.prefactors word sign n') :
    propOuter X G word sign n' * (X.fringe_gevrey word sign n' π).choose ≤ 1 / 8 := by
  have hG : 0 < (X.fringe_gevrey word sign n' π).choose :=
    (X.fringe_gevrey word sign n' π).choose_spec.1
  have hprop_le : propOuter X G word sign n' ≤
      1 / (8 * max 1 (X.fringe_gevrey word sign n' π).choose) := by
    unfold propOuter
    dsimp only
    refine (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_left _ _).trans ?_)))
    have hmem : 1 / (8 * max 1 (X.fringe_gevrey word sign n' π).choose) ∈
        (X.prefactors word sign n').image
          (fun π => 1 / (8 * max 1 (X.fringe_gevrey word sign n' π).choose)) :=
      Finset.mem_image_of_mem _ hπ
    exact (Finset.fold_min_le _).mpr (Or.inr ⟨_, hmem, le_refl _⟩)
  have hMpos : 0 < max 1 (X.fringe_gevrey word sign n' π).choose :=
    lt_of_lt_of_le one_pos (le_max_left _ _)
  have hM : (X.fringe_gevrey word sign n' π).choose ≤
      max 1 (X.fringe_gevrey word sign n' π).choose := le_max_right _ _
  have hMne : max 1 (X.fringe_gevrey word sign n' π).choose ≠ 0 := hMpos.ne'
  calc propOuter X G word sign n' * (X.fringe_gevrey word sign n' π).choose
      ≤ 1 / (8 * max 1 (X.fringe_gevrey word sign n' π).choose) *
          (X.fringe_gevrey word sign n' π).choose :=
        mul_le_mul_of_nonneg_right hprop_le hG.le
    _ ≤ 1 / (8 * max 1 (X.fringe_gevrey word sign n' π).choose) *
          max 1 (X.fringe_gevrey word sign n' π).choose :=
        mul_le_mul_of_nonneg_left hM (div_nonneg zero_le_one (mul_nonneg (by norm_num) hMpos.le))
    _ = 1 / 8 := by rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero (by norm_num) hMne) (by norm_num)]; ring

/-- The outer proportion times the formal Gevrey constant is at most `1/8`. -/
private lemma propOuter_mul_formal_aux (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (hπ : π ∈ X.prefactors word sign n') :
    propOuter X G word sign n' * (X.formal_bound word sign n' π).choose ≤ 1 / 8 := by
  have hG : 0 < (X.formal_bound word sign n' π).choose := (X.formal_bound word sign n' π).choose_spec.1
  have hprop_le : propOuter X G word sign n' ≤
      1 / (8 * max 1 (X.formal_bound word sign n' π).choose) := by
    unfold propOuter
    dsimp only
    refine (min_le_right _ _).trans ?_
    have hmem : 1 / (8 * max 1 (X.formal_bound word sign n' π).choose) ∈
        (X.prefactors word sign n').image
          (fun π => 1 / (8 * max 1 (X.formal_bound word sign n' π).choose)) :=
      Finset.mem_image_of_mem _ hπ
    exact (Finset.fold_min_le _).mpr (Or.inr ⟨_, hmem, le_refl _⟩)
  have hMpos : 0 < max 1 (X.formal_bound word sign n' π).choose :=
    lt_of_lt_of_le one_pos (le_max_left _ _)
  have hM : (X.formal_bound word sign n' π).choose ≤
      max 1 (X.formal_bound word sign n' π).choose := le_max_right _ _
  have hMne : max 1 (X.formal_bound word sign n' π).choose ≠ 0 := hMpos.ne'
  calc propOuter X G word sign n' * (X.formal_bound word sign n' π).choose
      ≤ 1 / (8 * max 1 (X.formal_bound word sign n' π).choose) *
          (X.formal_bound word sign n' π).choose :=
        mul_le_mul_of_nonneg_right hprop_le hG.le
    _ ≤ 1 / (8 * max 1 (X.formal_bound word sign n' π).choose) *
          max 1 (X.formal_bound word sign n' π).choose :=
        mul_le_mul_of_nonneg_left hM (div_nonneg zero_le_one (mul_nonneg (by norm_num) hMpos.le))
    _ = 1 / 8 := by rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero (by norm_num) hMne) (by norm_num)]; ring

/-- One coefficient of the formal charge series, with its Gevrey growth and the factor `(3/4)^s`
at the truncation index `s` (`s G₀ ≤ (3/4) ‖q‖`). -/
private lemma formal_term_bound_aux (X : AdditiveChargeData K model) (word : List (Fin a)) (sign : Bool)
    (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∀ (r s : ℕ) (w : ComplexSpace a), w ∈ X.room → ∀ ζ : Fin 5 → ℂ,
      (∀ i, ‖ζ i‖ ≤ X.radius) → ∀ q : ℂ, 0 < ‖q‖ →
      (s : ℝ) * (X.formal_bound word sign n' π).choose ≤ 3 / 4 * ‖q‖ →
      ‖chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * q⁻¹ ^ s‖ ≤
        Cs * ((X.formal_bound word sign n' π).choose ^ (r + 1) * (r.factorial : ℝ) * (3 / 4) ^ s) := by
  obtain ⟨Cs, hCs1, hCs⟩ := exists_chargeSeries_norm_bound 5
  refine ⟨Cs, hCs1, ?_⟩
  intro r s w hw ζ hζ q hq hs
  set G₀ := (X.formal_bound word sign n' π).choose with hG₀def
  have hspec := (X.formal_bound word sign n' π).choose_spec
  have hG₀pos : 0 < G₀ := hspec.1
  have hM : (0 : ℝ) ≤ G₀ ^ (r + s + 1) * (r.factorial : ℝ) * (s.factorial : ℝ) :=
    mul_nonneg (mul_nonneg (pow_nonneg hG₀pos.le _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hc := hCs X.radius (G₀ ^ (r + s + 1) * (r.factorial : ℝ) * (s.factorial : ℝ))
    (fun κ => X.formal word sign n' π r s κ w) ζ X.radius_positive hM
    (fun κ => hspec.2 r s κ w hw) hζ
  have hqinv : 0 ≤ ‖q‖⁻¹ := inv_nonneg.mpr (norm_nonneg q)
  have hCs0 : (0 : ℝ) ≤ Cs := by linarith
  rw [norm_mul, norm_pow, norm_inv]
  have hfac : (s.factorial : ℝ) * (G₀ / ‖q‖) ^ s ≤ (3 / 4) ^ s := by
    refine factorial_mul_pow_le_aux s (div_nonneg hG₀pos.le (norm_nonneg q)) ?_
    rw [← mul_div_assoc, div_le_iff₀ hq]
    exact hs
  have hK : (0 : ℝ) ≤ G₀ ^ (r + 1) * (r.factorial : ℝ) :=
    mul_nonneg (pow_nonneg hG₀pos.le _) (Nat.cast_nonneg _)
  calc ‖chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ‖ * ‖q‖⁻¹ ^ s
      ≤ (Cs * (G₀ ^ (r + s + 1) * (r.factorial : ℝ) * (s.factorial : ℝ))) * ‖q‖⁻¹ ^ s :=
        mul_le_mul_of_nonneg_right hc (pow_nonneg hqinv s)
    _ = Cs * (G₀ ^ (r + 1) * (r.factorial : ℝ)) * ((s.factorial : ℝ) * (G₀ / ‖q‖) ^ s) := by
        rw [div_eq_mul_inv, mul_pow]; ring
    _ ≤ Cs * (G₀ ^ (r + 1) * (r.factorial : ℝ)) * (3 / 4) ^ s :=
        mul_le_mul_of_nonneg_left hfac (mul_nonneg hCs0 hK)
    _ = Cs * ((G₀ ^ (r + 1)) * (r.factorial : ℝ) * (3 / 4) ^ s) := by ring

/-- Factoring the outer power out of a double sum. -/
private lemma sum_split_aux (U Q qi : ℂ) (R S : Finset ℕ) (f : ℕ → ℂ) (c : ℕ → ℕ → ℂ) :
    U * (∑ r ∈ R, f r * Q ^ r) - U * (∑ r ∈ R, ∑ s ∈ S, c r s * Q ^ r * qi ^ s) =
      U * ∑ r ∈ R, (f r - ∑ s ∈ S, c r s * qi ^ s) * Q ^ r := by
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [sub_mul, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun s _ => by ring

/-- The finite-anchor kernel of a primary inner clock in the outer bin `p` and its doubly binned optimal `h_q` series in
the inner bin `p'` differ by `C (1 + ‖y.1‖)^κc e^{-c |q|}` at the points of the fringe room of `p` in the middle room
where the inverse outer clock is at most `4 / binAnchor p`, the inverse inner clock of the slots is `q⁻¹`, the inner clock
`q` (the parameter slot) is large and the inner bin anchor is within the factor `8` of `|q|`.

Proof sketch: write `U` for `largePrefactorUnit`, `ζ := additiveSmallArgs hmodel X G (y.1, y.2.2)` (`‖ζ‖ < X.radius`),
`w := chartBoundedOrd G y.2.2 ∈ X.room`, `J := binOrderOuter … p`, `J' := binOrderInner … p'`. By `hinv` the difference is
`U Σ_{jQ < J} invClockQ^jQ E_jQ` with `E_jQ := X.fringe … jQ (binAnchor p) q ζ w − Σ_{jq < J'} chargeSeries (formal … jQ jq ·) ζ q⁻¹^jq`.
`X.inner_formal word sign n' π` (the room gives `q ∈ additiveInnerRoom`, `‖q‖ < binAnchor p`, the ratio) at a proportion
`prop' := min (inner_formal proportion₀) (propInner/64)` and `J'' := ⌊prop' ‖q‖⌋₊` (window for `‖q‖ ≥ Q₀`) bounds
`E_jQ` with `J''` in place of `J'` by `constant G₁^(jQ+1) jQ! e^{-decay ‖q‖}`; the formal terms `J'' ≤ jq < J'` are at most
`C G₂^(jQ+jq+1) jQ! jq! ‖q‖^{-jq}` (`X.formal_bound`, the charge series as in `exists_frozenInnerFormalSum_bound`) with
`G₂ jq / ‖q‖ ≤ 3/4` (`jq ≤ J' ≤ 6 propInner ‖q‖`, `propInner ≤ 1/(8 max 1 G₂)`), a tail `≤ C' (3/4)^{J''} ≤ C' e^{-(prop'/8)‖q‖}`
(as in `additiveInfinite_formalKernel_bound`, `P3rKernelBound.lean`). The outer sum: `‖invClockQ‖^jQ G^jQ jQ!` with
`jQ < J ≤ (3/4) propOuter binAnchor p` and `‖invClockQ‖ ≤ 4/binAnchor p` is at most `(3/8)^jQ` up to a constant
(`propOuter ≤ 1/(8 max 1 G)`, as in `norm_frozenOuterFringeSum_le`); `U` is bounded on the middle room
(`exists_largePrefactorUnit_bound`). Source: `06-additive.tex:1366–1400`. -/
theorem additiveFringe_doubleFormal_bound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (hπ : π ∈ X.prefactors word sign n') (uExp vExp : ℕ) :
    ∃ C c κc Q₀ : ℝ, 0 ≤ C ∧ 0 < c ∧ 0 ≤ κc ∧
      ∀ (y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)) (p p' : ℤ),
        (y.1, y.2.2) ∈ additiveGeomMidRoom hmodel X G →
        y ∈ additiveFringeRoomPrim hmodel X G sign p →
        ‖invClockQ hmodel X G (y.1, y.2.2)‖ ≤ 4 / binAnchor p →
        invClockInner X G (y.1, y.2.2) = (y.2.1)⁻¹ →
        Q₀ ≤ ‖y.2.1‖ → (1 / 8) * ‖y.2.1‖ ≤ binAnchor p' → binAnchor p' ≤ 8 * ‖y.2.1‖ →
        ‖additivePrefix_largeFringeKernel hmodel X G word sign n' π r0 uExp vExp p y -
            additivePrefix_doubleFormalKernel hmodel X G word sign n' π r0 uExp vExp p p' y‖ ≤
          C * (1 + ‖y.1‖) ^ κc * Real.exp (-(c * ‖y.2.1‖)) := by
  classical
  obtain ⟨Cs, hCs1, hterm⟩ := formal_term_bound_aux X word sign n' π
  obtain ⟨Mu, hMu0, hMu⟩ := exists_largePrefactorUnit_bound hmodel X G r0 π uExp vExp
  have hG₀spec := (X.formal_bound word sign n' π).choose_spec
  have hGfspec := (X.fringe_gevrey word sign n' π).choose_spec
  have hGispec := (X.inner_formal word sign n' π).choose_spec.choose_spec
  have hPI := propInner_pos_aux X word sign n'
  obtain ⟨hPIle, hPIG⟩ := propInner_bounds_aux X word sign n' π hπ
  have hPOf := propOuter_mul_fringe_aux X G word sign n' π hπ
  have hPOg := propOuter_mul_formal_aux X G word sign n' π hπ
  have hPOpos := propOuter_pos X G word sign n'
  set G₀ := (X.formal_bound word sign n' π).choose with hG₀def
  set Gf := (X.fringe_gevrey word sign n' π).choose with hGfdef
  set Gi := (X.inner_formal word sign n' π).choose with hGidef
  set P0 := (X.inner_formal word sign n' π).choose_spec.choose with hP0def
  set PI := propInner X word sign n' with hPIdef
  set PO := propOuter X G word sign n' with hPOdef
  set P := PI / 64 with hPdef
  have hG₀pos : 0 < G₀ := hG₀spec.1
  have hGfpos : 0 < Gf := hGfspec.1
  have hGipos : 0 < Gi := hGispec.1
  have hPpos : 0 < P := div_pos hPI (by norm_num)
  have hPle : P ≤ P0 := by rw [hPdef]; linarith
  obtain ⟨d, Cin, hd, hCin, hin⟩ := hGispec.2.2 P hPpos hPle
  set Gs := Gi + G₀ with hGsdef
  set Gc := Gf + G₀ with hGcdef
  have hGspos : 0 < Gs := by rw [hGsdef]; linarith
  have hGcpos : 0 < Gc := by rw [hGcdef]; linarith
  have hGiGs : Gi ≤ Gs := by rw [hGsdef]; linarith
  have hG₀Gs : G₀ ≤ Gs := by rw [hGsdef]; linarith
  have hlam : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hCs0 : 0 ≤ Cs := by linarith
  have hKc0 : 0 ≤ (1 + 4 * Cs) * Gc := mul_nonneg (by linarith) hGcpos.le
  set c := min d (min (P * Real.log (4 / 3) / 2) (Real.log (4 / 3) / (8 * Gs))) with hcdef
  have hcpos : 0 < c := lt_min hd (lt_min (div_pos (mul_pos hPpos hlam) (by norm_num))
    (div_pos hlam (mul_pos (by norm_num) hGspos)))
  have hc_d : c ≤ d := min_le_left _ _
  have hc_P : c ≤ P * Real.log (4 / 3) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hc_G : c ≤ Real.log (4 / 3) / (8 * Gs) := (min_le_right _ _).trans (min_le_right _ _)
  have hCnn : 0 ≤ 2 * Cin * Gi + 8 * Cs * G₀ + 16 * (1 + 4 * Cs) * Gc := by
    have h1 := mul_pos hCin hGipos
    have h2 := mul_pos (show (0 : ℝ) < Cs by linarith) hG₀pos
    have h3 := mul_pos (show (0 : ℝ) < 1 + 4 * Cs by linarith) hGcpos
    linarith
  refine ⟨Mu * (2 * Cin * Gi + 8 * Cs * G₀ + 16 * (1 + 4 * Cs) * Gc), c, 0, 2 / P,
    mul_nonneg hMu0 hCnn, hcpos, le_refl 0, ?_⟩
  intro y p p' hmid hroom hQ hinv hQ0 hp1 hp2
  rw [Real.rpow_zero, mul_one]
  obtain ⟨-, hqin, hqA, hrat⟩ := hroom
  have hζn : ‖additiveSmallArgs hmodel X G (y.1, y.2.2)‖ ≤ 3 / 4 * X.radius := hmid.2.2.2
  have hζi : ∀ i, ‖additiveSmallArgs hmodel X G (y.1, y.2.2) i‖ ≤ X.radius := fun i =>
    (norm_le_pi_norm _ i).trans (hζn.trans (by linarith [X.radius_positive]))
  have hζball : additiveSmallArgs hmodel X G (y.1, y.2.2) ∈ Metric.ball (0 : Fin 5 → ℂ) X.radius := by
    rw [mem_ball_zero_iff]; linarith [X.radius_positive]
  have hdom : y.2.2 ∈ additiveGeomOrdDomain X G :=
    Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) hmid.1
  have hw : chartBoundedOrd G y.2.2 ∈ X.room := (additiveGeomOrdDomain_subset_target X G hdom).1.2
  have hMuU := hMu (y.1, y.2.2) hmid
  have hA : 0 < binAnchor p := binAnchor_pos p
  have hPq : 2 ≤ P * ‖y.2.1‖ := by
    rw [mul_comm]; exact (div_le_iff₀ hPpos).mp hQ0
  have hqpos : 0 < ‖y.2.1‖ := lt_of_lt_of_le (div_pos two_pos hPpos) hQ0
  simp only [additivePrefix_largeFringeKernel, additivePrefix_doubleFormalKernel, hinv]
  set q := y.2.1 with hqdef
  set A := binAnchor p with hAdef
  set ζ := additiveSmallArgs hmodel X G (y.1, y.2.2) with hζdef
  set w := chartBoundedOrd G y.2.2 with hwdef
  set Q := invClockQ hmodel X G (y.1, y.2.2) with hQdef
  set U := largePrefactorUnit hmodel X G r0 π uExp vExp (y.1, y.2.2) with hUdef
  obtain ⟨Jin, hJin⟩ : ∃ J : ℕ, J = ⌊P * ‖q‖⌋₊ := ⟨_, rfl⟩
  have hJin1 : P * ‖q‖ ≤ 2 * (Jin : ℝ) := by
    rw [hJin]
    have h := Nat.lt_floor_add_one (P * ‖q‖)
    linarith
  have hJin2 : (Jin : ℝ) ≤ P * ‖q‖ := by
    rw [hJin]
    exact Nat.floor_le (mul_nonneg hPpos.le hqpos.le)
  have hJo_le : ((binOrderOuter X G word sign n' p : ℕ) : ℝ) ≤ 3 / 4 * PO * A :=
    Nat.floor_le (mul_nonneg (mul_nonneg (by norm_num) hPOpos.le) hA.le)
  have hJp_le : ((binOrderInner X word sign n' p' : ℕ) : ℝ) ≤ 3 / 4 * PI * binAnchor p' :=
    Nat.floor_le (mul_nonneg (mul_nonneg (by norm_num) hPI.le) (binAnchor_pos p').le)
  have hJp6 : ((binOrderInner X word sign n' p' : ℕ) : ℝ) ≤ 6 * PI * ‖q‖ := by
    have h8 : PI * binAnchor p' ≤ PI * (8 * ‖q‖) := mul_le_mul_of_nonneg_left hp2 hPI.le
    linarith
  have hJpin : Jin ≤ binOrderInner X word sign n' p' := by
    have hle : P * ‖q‖ ≤ 3 / 4 * PI * binAnchor p' := by
      have h1 : PI * (1 / 8 * ‖q‖) ≤ PI * binAnchor p' := mul_le_mul_of_nonneg_left hp1 hPI.le
      have h2 : 0 ≤ PI * ‖q‖ := mul_nonneg hPI.le hqpos.le
      rw [hPdef]
      linarith
    rw [hJin]
    exact Nat.floor_le_floor hle
  have hsJ : ∀ s : ℕ, s ≤ binOrderInner X word sign n' p' → (s : ℝ) * G₀ ≤ 3 / 4 * ‖q‖ := by
    intro s hs
    have hs' : (s : ℝ) ≤ 6 * PI * ‖q‖ := (Nat.cast_le.mpr hs).trans hJp6
    calc (s : ℝ) * G₀ ≤ 6 * PI * ‖q‖ * G₀ := mul_le_mul_of_nonneg_right hs' hG₀pos.le
      _ = 6 * ‖q‖ * (PI * G₀) := by ring
      _ ≤ 6 * ‖q‖ * (1 / 8) := mul_le_mul_of_nonneg_left hPIG (mul_nonneg (by norm_num) hqpos.le)
      _ = 3 / 4 * ‖q‖ := by ring
  generalize binOrderOuter X G word sign n' p = Jo at hJo_le ⊢
  generalize binOrderInner X word sign n' p' = Jp at hJp_le hJp6 hJpin hsJ ⊢
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌊‖q‖ / (8 * Gs)⌋₊ := ⟨_, rfl⟩
  have hN1 : (N : ℝ) ≤ ‖q‖ / (8 * Gs) := by
    rw [hN]; exact Nat.floor_le (div_nonneg hqpos.le (by linarith))
  have hN2 : ‖q‖ / (8 * Gs) - 1 ≤ (N : ℝ) := by
    have h := Nat.lt_floor_add_one (‖q‖ / (8 * Gs))
    rw [hN]; linarith
  have hr_out : ∀ r : ℕ, r < Jo → (r : ℝ) * (Gc * (4 / A)) ≤ 3 / 4 := by
    intro r hr
    have hr' : (r : ℝ) ≤ 3 / 4 * PO * A := (Nat.cast_le.mpr hr.le).trans hJo_le
    have hx : 0 ≤ Gc * (4 / A) := mul_nonneg hGcpos.le (div_nonneg (by norm_num) hA.le)
    have hAne : A ≠ 0 := hA.ne'
    have hPOGc : PO * Gc = PO * Gf + PO * G₀ := by rw [hGcdef]; ring
    calc (r : ℝ) * (Gc * (4 / A)) ≤ 3 / 4 * PO * A * (Gc * (4 / A)) :=
          mul_le_mul_of_nonneg_right hr' hx
      _ = 3 * (PO * Gc) := by field_simp <;> ring
      _ ≤ 3 / 4 := by linarith
  have hr_in : ∀ r : ℕ, r ≤ N → ∀ G' : ℝ, 0 ≤ G' → G' ≤ Gs →
      (r : ℝ) * (G' * (4 / A)) ≤ 1 / 2 := by
    intro r hr G' hG' hGs'
    have h4 : G' * (4 / A) ≤ Gs * (4 / ‖q‖) :=
      mul_le_mul hGs' (div_le_div_of_nonneg_left (by norm_num) hqpos hqA.le)
        (div_nonneg (by norm_num) hA.le) hGspos.le
    have hrN : (r : ℝ) ≤ ‖q‖ / (8 * Gs) := (Nat.cast_le.mpr hr).trans hN1
    calc (r : ℝ) * (G' * (4 / A)) ≤ (r : ℝ) * (Gs * (4 / ‖q‖)) :=
          mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg r)
      _ ≤ ‖q‖ / (8 * Gs) * (Gs * (4 / ‖q‖)) :=
          mul_le_mul_of_nonneg_right hrN (mul_nonneg hGspos.le (div_nonneg (by norm_num) hqpos.le))
      _ = 1 / 2 := by field_simp <;> ring
  -- the per-degree bounds
  have hf_bd : ∀ r : ℕ, ‖X.fringe word sign n' π r A q ζ w‖ ≤ Gf ^ (r + 1) * (r.factorial : ℝ) :=
    fun r => hGfspec.2 r A q ζ w hqin hqA hζball hw hrat
  have hg_bd : ∀ r : ℕ, ‖∑ s ∈ Finset.range Jp,
      chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * q⁻¹ ^ s‖ ≤
        Cs * (G₀ ^ (r + 1) * (r.factorial : ℝ) * 4) := by
    intro r
    have hsum4 : ∑ s ∈ Finset.range Jp, (3 / 4 : ℝ) ^ s ≤ 4 := by
      have h := three_quarters_geom_Ico_aux 0 Jp
      rw [Finset.range_eq_Ico]
      simpa using h
    calc ‖∑ s ∈ Finset.range Jp, chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * q⁻¹ ^ s‖
        ≤ ∑ s ∈ Finset.range Jp,
            ‖chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * q⁻¹ ^ s‖ := norm_sum_le _ _
      _ ≤ ∑ s ∈ Finset.range Jp, Cs * (G₀ ^ (r + 1) * (r.factorial : ℝ) * (3 / 4) ^ s) :=
          Finset.sum_le_sum fun s hs =>
            hterm r s w hw ζ hζi q hqpos (hsJ s (Finset.mem_range.mp hs).le)
      _ = Cs * (G₀ ^ (r + 1) * (r.factorial : ℝ)) * ∑ s ∈ Finset.range Jp, (3 / 4 : ℝ) ^ s := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by ring
      _ ≤ Cs * (G₀ ^ (r + 1) * (r.factorial : ℝ)) * 4 :=
          mul_le_mul_of_nonneg_left hsum4
            (mul_nonneg hCs0 (mul_nonneg (pow_nonneg hG₀pos.le _) (Nat.cast_nonneg _)))
      _ = Cs * (G₀ ^ (r + 1) * (r.factorial : ℝ) * 4) := by ring
  have htail_bd : ∀ r : ℕ, ‖(∑ s ∈ Finset.range Jp,
        chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * q⁻¹ ^ s) -
      ∑ s ∈ Finset.range Jin, chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * q⁻¹ ^ s‖ ≤
        Cs * (G₀ ^ (r + 1) * (r.factorial : ℝ) * (4 * (3 / 4 : ℝ) ^ Jin)) := by
    intro r
    have hsplit : ∑ s ∈ Finset.range Jin, chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * q⁻¹ ^ s
        + ∑ s ∈ Finset.Ico Jin Jp, chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * q⁻¹ ^ s
        = ∑ s ∈ Finset.range Jp, chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * q⁻¹ ^ s :=
      Finset.sum_range_add_sum_Ico _ hJpin
    have hdiff : (∑ s ∈ Finset.range Jp, chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * q⁻¹ ^ s)
        - ∑ s ∈ Finset.range Jin, chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * q⁻¹ ^ s
        = ∑ s ∈ Finset.Ico Jin Jp, chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * q⁻¹ ^ s := by
      rw [← hsplit]; ring
    rw [hdiff]
    calc ‖∑ s ∈ Finset.Ico Jin Jp, chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * q⁻¹ ^ s‖
        ≤ ∑ s ∈ Finset.Ico Jin Jp,
            ‖chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * q⁻¹ ^ s‖ := norm_sum_le _ _
      _ ≤ ∑ s ∈ Finset.Ico Jin Jp, Cs * (G₀ ^ (r + 1) * (r.factorial : ℝ) * (3 / 4) ^ s) :=
          Finset.sum_le_sum fun s hs =>
            hterm r s w hw ζ hζi q hqpos (hsJ s (Finset.mem_Ico.mp hs).2.le)
      _ = Cs * (G₀ ^ (r + 1) * (r.factorial : ℝ)) * ∑ s ∈ Finset.Ico Jin Jp, (3 / 4 : ℝ) ^ s := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by ring
      _ ≤ Cs * (G₀ ^ (r + 1) * (r.factorial : ℝ)) * (4 * (3 / 4 : ℝ) ^ Jin) :=
          mul_le_mul_of_nonneg_left (three_quarters_geom_Ico_aux Jin Jp)
            (mul_nonneg hCs0 (mul_nonneg (pow_nonneg hG₀pos.le _) (Nat.cast_nonneg _)))
      _ = Cs * (G₀ ^ (r + 1) * (r.factorial : ℝ) * (4 * (3 / 4 : ℝ) ^ Jin)) := by ring
  have hin_bd : ∀ r : ℕ, ‖X.fringe word sign n' π r A q ζ w -
      ∑ s ∈ Finset.range Jin, chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * q⁻¹ ^ s‖ ≤
        Cin * Gi ^ (r + 1) * (r.factorial : ℝ) * Real.exp (-(d * ‖q‖)) := fun r =>
    hin r A q ζ w hqin hqA hζball hw hrat Jin hJin1 hJin2
  have hE1nn : 0 ≤ Cin * Gi * Real.exp (-(d * ‖q‖)) + 4 * Cs * G₀ * (3 / 4 : ℝ) ^ Jin := by
    have h1 : 0 ≤ Cin * Gi * Real.exp (-(d * ‖q‖)) :=
      mul_nonneg (mul_nonneg hCin.le hGipos.le) (Real.exp_pos _).le
    have h2 : 0 ≤ 4 * Cs * G₀ * (3 / 4 : ℝ) ^ Jin :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCs0) hG₀pos.le) (pow_nonneg (by norm_num) _)
    linarith
  -- the refined bound on the early outer degrees `r ≤ N`
  have hFr_ref : ∀ r : ℕ, r ≤ N →
      ‖X.fringe word sign n' π r A q ζ w - ∑ s ∈ Finset.range Jp,
          chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * q⁻¹ ^ s‖ * ‖Q‖ ^ r ≤
        (Cin * Gi * Real.exp (-(d * ‖q‖)) + 4 * Cs * G₀ * (3 / 4 : ℝ) ^ Jin) * (1 / 2) ^ r := by
    intro r hr
    have hsplit : ‖X.fringe word sign n' π r A q ζ w - ∑ s ∈ Finset.range Jp,
          chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * q⁻¹ ^ s‖ ≤
        Cin * Gi ^ (r + 1) * (r.factorial : ℝ) * Real.exp (-(d * ‖q‖)) +
          Cs * (G₀ ^ (r + 1) * (r.factorial : ℝ) * (4 * (3 / 4 : ℝ) ^ Jin)) := by
      have e : X.fringe word sign n' π r A q ζ w - ∑ s ∈ Finset.range Jp,
            chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * q⁻¹ ^ s =
          (X.fringe word sign n' π r A q ζ w - ∑ s ∈ Finset.range Jin,
            chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * q⁻¹ ^ s) -
          ((∑ s ∈ Finset.range Jp, chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * q⁻¹ ^ s) -
            ∑ s ∈ Finset.range Jin, chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * q⁻¹ ^ s) := by
        ring
      rw [e]
      exact (norm_sub_le _ _).trans (add_le_add (hin_bd r) (htail_bd r))
    have hQr : ‖Q‖ ^ r ≤ (4 / A) ^ r := pow_le_pow_left₀ (norm_nonneg _) hQ r
    have hbnn := (norm_nonneg _).trans hsplit
    have hmul := mul_le_mul hsplit hQr (pow_nonneg (norm_nonneg _) r) hbnn
    have hfac1 : (r.factorial : ℝ) * (Gi * (4 / A)) ^ r ≤ (1 / 2) ^ r :=
      factorial_mul_pow_le_aux r (mul_nonneg hGipos.le (div_nonneg (by norm_num) hA.le))
        (hr_in r hr Gi hGipos.le hGiGs)
    have hfac2 : (r.factorial : ℝ) * (G₀ * (4 / A)) ^ r ≤ (1 / 2) ^ r :=
      factorial_mul_pow_le_aux r (mul_nonneg hG₀pos.le (div_nonneg (by norm_num) hA.le))
        (hr_in r hr G₀ hG₀pos.le hG₀Gs)
    have hCe : 0 ≤ Cin * Gi * Real.exp (-(d * ‖q‖)) :=
      mul_nonneg (mul_nonneg hCin.le hGipos.le) (Real.exp_pos _).le
    have hCs4 : 0 ≤ 4 * Cs * (3 / 4 : ℝ) ^ Jin * G₀ :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCs0) (pow_nonneg (by norm_num) _)) hG₀pos.le
    calc ‖X.fringe word sign n' π r A q ζ w - ∑ s ∈ Finset.range Jp,
          chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * q⁻¹ ^ s‖ * ‖Q‖ ^ r
        ≤ (Cin * Gi ^ (r + 1) * (r.factorial : ℝ) * Real.exp (-(d * ‖q‖)) +
            Cs * (G₀ ^ (r + 1) * (r.factorial : ℝ) * (4 * (3 / 4 : ℝ) ^ Jin))) * (4 / A) ^ r := hmul
      _ = Cin * Gi * Real.exp (-(d * ‖q‖)) * ((r.factorial : ℝ) * (Gi * (4 / A)) ^ r) +
            4 * Cs * (3 / 4 : ℝ) ^ Jin * G₀ * ((r.factorial : ℝ) * (G₀ * (4 / A)) ^ r) := by ring
      _ ≤ Cin * Gi * Real.exp (-(d * ‖q‖)) * (1 / 2) ^ r +
            4 * Cs * (3 / 4 : ℝ) ^ Jin * G₀ * (1 / 2) ^ r :=
          add_le_add (mul_le_mul_of_nonneg_left hfac1 hCe) (mul_le_mul_of_nonneg_left hfac2 hCs4)
      _ = (Cin * Gi * Real.exp (-(d * ‖q‖)) + 4 * Cs * G₀ * (3 / 4 : ℝ) ^ Jin) * (1 / 2) ^ r := by
          ring
  -- the crude bound on all outer degrees `r < Jo`
  have hFr_cr : ∀ r : ℕ, r < Jo →
      ‖X.fringe word sign n' π r A q ζ w - ∑ s ∈ Finset.range Jp,
          chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * q⁻¹ ^ s‖ * ‖Q‖ ^ r ≤
        (1 + 4 * Cs) * Gc * (3 / 4 : ℝ) ^ r := by
    intro r hr
    have hfc : Gf ≤ Gc := by rw [hGcdef]; linarith
    have hgc : G₀ ≤ Gc := by rw [hGcdef]; linarith
    have h1 : Gf ^ (r + 1) * (r.factorial : ℝ) ≤ Gc ^ (r + 1) * (r.factorial : ℝ) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hGfpos.le hfc _) (Nat.cast_nonneg _)
    have h2 : G₀ ^ (r + 1) * (r.factorial : ℝ) * 4 ≤ Gc ^ (r + 1) * (r.factorial : ℝ) * 4 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hG₀pos.le hgc _) (Nat.cast_nonneg _))
        (by norm_num)
    have hsplit : ‖X.fringe word sign n' π r A q ζ w - ∑ s ∈ Finset.range Jp,
          chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * q⁻¹ ^ s‖ ≤
        (1 + 4 * Cs) * (Gc ^ (r + 1) * (r.factorial : ℝ)) := by
      calc ‖X.fringe word sign n' π r A q ζ w - ∑ s ∈ Finset.range Jp,
              chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * q⁻¹ ^ s‖
          ≤ ‖X.fringe word sign n' π r A q ζ w‖ + ‖∑ s ∈ Finset.range Jp,
              chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * q⁻¹ ^ s‖ := norm_sub_le _ _
        _ ≤ Gf ^ (r + 1) * (r.factorial : ℝ) + Cs * (G₀ ^ (r + 1) * (r.factorial : ℝ) * 4) :=
          add_le_add (hf_bd r) (hg_bd r)
        _ ≤ Gc ^ (r + 1) * (r.factorial : ℝ) + Cs * (Gc ^ (r + 1) * (r.factorial : ℝ) * 4) :=
          add_le_add h1 (mul_le_mul_of_nonneg_left h2 hCs0)
        _ = (1 + 4 * Cs) * (Gc ^ (r + 1) * (r.factorial : ℝ)) := by ring
    have hbnn : 0 ≤ (1 + 4 * Cs) * (Gc ^ (r + 1) * (r.factorial : ℝ)) :=
      mul_nonneg (by linarith) (mul_nonneg (pow_nonneg hGcpos.le _) (Nat.cast_nonneg _))
    have hmul := mul_le_mul hsplit (pow_le_pow_left₀ (norm_nonneg _) hQ r)
      (pow_nonneg (norm_nonneg _) r) hbnn
    have hfac : (r.factorial : ℝ) * (Gc * (4 / A)) ^ r ≤ (3 / 4) ^ r :=
      factorial_mul_pow_le_aux r (mul_nonneg hGcpos.le (div_nonneg (by norm_num) hA.le)) (hr_out r hr)
    calc ‖X.fringe word sign n' π r A q ζ w - ∑ s ∈ Finset.range Jp,
          chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * q⁻¹ ^ s‖ * ‖Q‖ ^ r
        ≤ (1 + 4 * Cs) * (Gc ^ (r + 1) * (r.factorial : ℝ)) * (4 / A) ^ r := hmul
      _ = (1 + 4 * Cs) * Gc * ((r.factorial : ℝ) * (Gc * (4 / A)) ^ r) := by ring
      _ ≤ (1 + 4 * Cs) * Gc * (3 / 4) ^ r :=
          mul_le_mul_of_nonneg_left hfac (mul_nonneg (by linarith) hGcpos.le)
      _ = (1 + 4 * Cs) * Gc * (3 / 4 : ℝ) ^ r := by ring
  -- summing over the outer degrees
  have hsum : ∑ r ∈ Finset.range Jo,
      ‖X.fringe word sign n' π r A q ζ w - ∑ s ∈ Finset.range Jp,
          chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * q⁻¹ ^ s‖ * ‖Q‖ ^ r ≤
        2 * (Cin * Gi * Real.exp (-(d * ‖q‖)) + 4 * Cs * G₀ * (3 / 4 : ℝ) ^ Jin) +
          4 * ((1 + 4 * Cs) * Gc) * (3 / 4 : ℝ) ^ N := by
    rcases le_total N Jo with hNJ | hJN
    · rw [← Finset.sum_range_add_sum_Ico _ hNJ]
      have h1 : ∑ r ∈ Finset.range N,
          ‖X.fringe word sign n' π r A q ζ w - ∑ s ∈ Finset.range Jp,
              chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * q⁻¹ ^ s‖ * ‖Q‖ ^ r ≤
            2 * (Cin * Gi * Real.exp (-(d * ‖q‖)) + 4 * Cs * G₀ * (3 / 4 : ℝ) ^ Jin) := by
        calc _ ≤ ∑ r ∈ Finset.range N,
              (Cin * Gi * Real.exp (-(d * ‖q‖)) + 4 * Cs * G₀ * (3 / 4 : ℝ) ^ Jin) * (1 / 2) ^ r :=
              Finset.sum_le_sum fun r hr => hFr_ref r (le_of_lt (Finset.mem_range.mp hr))
          _ = (Cin * Gi * Real.exp (-(d * ‖q‖)) + 4 * Cs * G₀ * (3 / 4 : ℝ) ^ Jin) *
                ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ r := by rw [Finset.mul_sum]
          _ ≤ (Cin * Gi * Real.exp (-(d * ‖q‖)) + 4 * Cs * G₀ * (3 / 4 : ℝ) ^ Jin) * 2 :=
              mul_le_mul_of_nonneg_left (sum_geometric_two_le N) hE1nn
          _ = 2 * (Cin * Gi * Real.exp (-(d * ‖q‖)) + 4 * Cs * G₀ * (3 / 4 : ℝ) ^ Jin) := by ring
      have h2 : ∑ r ∈ Finset.Ico N Jo,
          ‖X.fringe word sign n' π r A q ζ w - ∑ s ∈ Finset.range Jp,
              chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * q⁻¹ ^ s‖ * ‖Q‖ ^ r ≤
            4 * ((1 + 4 * Cs) * Gc) * (3 / 4 : ℝ) ^ N := by
        calc _ ≤ ∑ r ∈ Finset.Ico N Jo, (1 + 4 * Cs) * Gc * (3 / 4 : ℝ) ^ r :=
              Finset.sum_le_sum fun r hr => hFr_cr r (Finset.mem_Ico.mp hr).2
          _ = (1 + 4 * Cs) * Gc * ∑ r ∈ Finset.Ico N Jo, (3 / 4 : ℝ) ^ r := by rw [Finset.mul_sum]
          _ ≤ (1 + 4 * Cs) * Gc * (4 * (3 / 4 : ℝ) ^ N) :=
              mul_le_mul_of_nonneg_left (three_quarters_geom_Ico_aux N Jo) hKc0
          _ = 4 * ((1 + 4 * Cs) * Gc) * (3 / 4 : ℝ) ^ N := by ring
      linarith
    · have h1 : ∑ r ∈ Finset.range Jo,
          ‖X.fringe word sign n' π r A q ζ w - ∑ s ∈ Finset.range Jp,
              chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * q⁻¹ ^ s‖ * ‖Q‖ ^ r ≤
            2 * (Cin * Gi * Real.exp (-(d * ‖q‖)) + 4 * Cs * G₀ * (3 / 4 : ℝ) ^ Jin) := by
        calc _ ≤ ∑ r ∈ Finset.range Jo,
              (Cin * Gi * Real.exp (-(d * ‖q‖)) + 4 * Cs * G₀ * (3 / 4 : ℝ) ^ Jin) * (1 / 2) ^ r :=
              Finset.sum_le_sum fun r hr =>
                hFr_ref r (le_trans (le_of_lt (Finset.mem_range.mp hr)) hJN)
          _ = (Cin * Gi * Real.exp (-(d * ‖q‖)) + 4 * Cs * G₀ * (3 / 4 : ℝ) ^ Jin) *
                ∑ r ∈ Finset.range Jo, (1 / 2 : ℝ) ^ r := by rw [Finset.mul_sum]
          _ ≤ (Cin * Gi * Real.exp (-(d * ‖q‖)) + 4 * Cs * G₀ * (3 / 4 : ℝ) ^ Jin) * 2 :=
              mul_le_mul_of_nonneg_left (sum_geometric_two_le Jo) hE1nn
          _ = 2 * (Cin * Gi * Real.exp (-(d * ‖q‖)) + 4 * Cs * G₀ * (3 / 4 : ℝ) ^ Jin) := by ring
      have h2 : 0 ≤ 4 * ((1 + 4 * Cs) * Gc) * (3 / 4 : ℝ) ^ N :=
        mul_nonneg (mul_nonneg (by norm_num) hKc0) (pow_nonneg (by norm_num) _)
      linarith
  have hSbound : ‖∑ r ∈ Finset.range Jo,
      (X.fringe word sign n' π r A q ζ w - ∑ s ∈ Finset.range Jp,
          chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * q⁻¹ ^ s) * Q ^ r‖ ≤
        2 * (Cin * Gi * Real.exp (-(d * ‖q‖)) + 4 * Cs * G₀ * (3 / 4 : ℝ) ^ Jin) +
          4 * ((1 + 4 * Cs) * Gc) * (3 / 4 : ℝ) ^ N := by
    refine (norm_sum_le _ _).trans (le_trans (le_of_eq ?_) hsum)
    exact Finset.sum_congr rfl fun r _ => by rw [norm_mul, norm_pow]
  -- the exponential bounds
  have hε : 0 < Real.exp (-(c * ‖q‖)) := Real.exp_pos _
  have hE1ε : Cin * Gi * Real.exp (-(d * ‖q‖)) + 4 * Cs * G₀ * (3 / 4 : ℝ) ^ Jin ≤
      (Cin * Gi + 4 * Cs * G₀) * Real.exp (-(c * ‖q‖)) := by
    have h1 : Real.exp (-(d * ‖q‖)) ≤ Real.exp (-(c * ‖q‖)) := by
      apply Real.exp_le_exp.mpr
      have hcd : c * ‖q‖ ≤ d * ‖q‖ := mul_le_mul_of_nonneg_right hc_d hqpos.le
      linarith
    have hJl : c * ‖q‖ ≤ (Jin : ℝ) * Real.log (4 / 3) := by
      have a1 : c * ‖q‖ ≤ P * Real.log (4 / 3) / 2 * ‖q‖ := mul_le_mul_of_nonneg_right hc_P hqpos.le
      have a2 : P * ‖q‖ * Real.log (4 / 3) ≤ 2 * (Jin : ℝ) * Real.log (4 / 3) :=
        mul_le_mul_of_nonneg_right hJin1 hlam.le
      linarith
    have h2 : (3 / 4 : ℝ) ^ Jin ≤ Real.exp (-(c * ‖q‖)) := by
      rw [three_quarters_pow_aux]
      exact Real.exp_le_exp.mpr (by linarith)
    have e1 : Cin * Gi * Real.exp (-(d * ‖q‖)) ≤ Cin * Gi * Real.exp (-(c * ‖q‖)) :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg hCin.le hGipos.le)
    have e2 : 4 * Cs * G₀ * (3 / 4 : ℝ) ^ Jin ≤ 4 * Cs * G₀ * Real.exp (-(c * ‖q‖)) :=
      mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg (by norm_num) hCs0) hG₀pos.le)
    linarith
  have hN3 : (3 / 4 : ℝ) ^ N ≤ 4 / 3 * Real.exp (-(c * ‖q‖)) := by
    have hb : c * ‖q‖ ≤ ((N : ℝ) + 1) * Real.log (4 / 3) := by
      have b1 : c * ‖q‖ ≤ Real.log (4 / 3) / (8 * Gs) * ‖q‖ :=
        mul_le_mul_of_nonneg_right hc_G hqpos.le
      have b3 : ‖q‖ / (8 * Gs) ≤ (N : ℝ) + 1 := by linarith
      have b4 : Real.log (4 / 3) * (‖q‖ / (8 * Gs)) ≤ Real.log (4 / 3) * ((N : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left b3 hlam.le
      have b2 : Real.log (4 / 3) / (8 * Gs) * ‖q‖ = Real.log (4 / 3) * (‖q‖ / (8 * Gs)) := by ring
      linarith
    have hexp : Real.exp (-(N : ℝ) * Real.log (4 / 3)) ≤
        Real.exp (Real.log (4 / 3) + -(c * ‖q‖)) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4 / 3)] at hexp
    rw [three_quarters_pow_aux]
    exact hexp
  have hKε : 0 ≤ (1 + 4 * Cs) * Gc * Real.exp (-(c * ‖q‖)) :=
    mul_nonneg hKc0 hε.le
  have hKc4 : 4 * ((1 + 4 * Cs) * Gc) * (3 / 4 : ℝ) ^ N ≤
      4 * ((1 + 4 * Cs) * Gc) * (4 / 3 * Real.exp (-(c * ‖q‖))) :=
    mul_le_mul_of_nonneg_left hN3 (mul_nonneg (by norm_num) hKc0)
  have hfin1 : 2 * (Cin * Gi * Real.exp (-(d * ‖q‖)) + 4 * Cs * G₀ * (3 / 4 : ℝ) ^ Jin) +
      4 * ((1 + 4 * Cs) * Gc) * (3 / 4 : ℝ) ^ N ≤
        (2 * Cin * Gi + 8 * Cs * G₀ + 16 * (1 + 4 * Cs) * Gc) * Real.exp (-(c * ‖q‖)) := by
    linarith
  -- assemble
  calc _ = ‖U * ∑ r ∈ Finset.range Jo,
        (X.fringe word sign n' π r A q ζ w - ∑ s ∈ Finset.range Jp,
          chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * q⁻¹ ^ s) * Q ^ r‖ := by
        congr 1
        exact sum_split_aux U Q q⁻¹ (Finset.range Jo) (Finset.range Jp)
          (fun r => X.fringe word sign n' π r A q ζ w)
          (fun r s => chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ)
    _ = ‖U‖ * ‖∑ r ∈ Finset.range Jo,
        (X.fringe word sign n' π r A q ζ w - ∑ s ∈ Finset.range Jp,
          chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * q⁻¹ ^ s) * Q ^ r‖ :=
        norm_mul _ _
    _ ≤ Mu * ‖∑ r ∈ Finset.range Jo,
        (X.fringe word sign n' π r A q ζ w - ∑ s ∈ Finset.range Jp,
          chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * q⁻¹ ^ s) * Q ^ r‖ :=
        mul_le_mul_of_nonneg_right hMuU (norm_nonneg _)
    _ ≤ Mu * (2 * (Cin * Gi * Real.exp (-(d * ‖q‖)) + 4 * Cs * G₀ * (3 / 4 : ℝ) ^ Jin) +
          4 * ((1 + 4 * Cs) * Gc) * (3 / 4 : ℝ) ^ N) :=
        mul_le_mul_of_nonneg_left hSbound hMu0
    _ ≤ Mu * ((2 * Cin * Gi + 8 * Cs * G₀ + 16 * (1 + 4 * Cs) * Gc) * Real.exp (-(c * ‖q‖))) :=
        mul_le_mul_of_nonneg_left hfin1 hMu0
    _ = Mu * (2 * Cin * Gi + 8 * Cs * G₀ + 16 * (1 + 4 * Cs) * Gc) * Real.exp (-(c * ‖q‖)) := by
        ring


end Hilbert16.AdditiveA
