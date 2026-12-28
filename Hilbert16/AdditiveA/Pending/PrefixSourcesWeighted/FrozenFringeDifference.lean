import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.FrozenOuterFringeBound
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.OptimalGevreySum
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # Neighbouring frozen outer fringe sums -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A coefficient with `‖c‖ ≤ M G^(r+1) r!` gives `‖c z^r‖ ≤ M G x^r` once `G r ‖z‖ ≤ x`. -/
private lemma frozenDiff_summand_bound {G M x : ℝ} {r : ℕ} {c z : ℂ} (hG : 0 ≤ G) (hM : 0 ≤ M)
    (hc : ‖c‖ ≤ M * G ^ (r + 1) * (r.factorial : ℝ))
    (hGr : G * (r : ℝ) * ‖z‖ ≤ x) : ‖c * z ^ r‖ ≤ M * G * x ^ r := by
  have hfac : (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast Nat.factorial_le_pow r
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hGz : 0 ≤ G * ‖z‖ := mul_nonneg hG hz0
  have hGzr : 0 ≤ G * ‖z‖ * (r : ℝ) := mul_nonneg hGz (Nat.cast_nonneg r)
  calc ‖c * z ^ r‖ = ‖c‖ * ‖z‖ ^ r := by rw [norm_mul, norm_pow]
    _ ≤ M * G ^ (r + 1) * (r.factorial : ℝ) * ‖z‖ ^ r :=
        mul_le_mul_of_nonneg_right hc (pow_nonneg hz0 r)
    _ = M * G * ((G * ‖z‖) ^ r * (r.factorial : ℝ)) := by ring
    _ ≤ M * G * ((G * ‖z‖) ^ r * (r : ℝ) ^ r) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hM hG)
        exact mul_le_mul_of_nonneg_left hfac (pow_nonneg hGz r)
    _ = M * G * (G * ‖z‖ * (r : ℝ)) ^ r := by rw [← mul_pow]
    _ ≤ M * G * x ^ r := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hM hG)
        exact pow_le_pow_left₀ hGzr (by linarith [hGr]) r

/-- Geometric bound over an interval of degrees. -/
private lemma frozenDiff_geom_Ico {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (m n : ℕ) :
    ∑ i ∈ Finset.Ico m n, x ^ i ≤ x ^ m / (1 - x) := by
  have hclosed : ∀ d : ℕ, (∑ i ∈ Finset.Ico m (m + d), x ^ i) * (1 - x) = x ^ m - x ^ (m + d) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right m d), add_mul, ih]
      ring
  rcases le_total m n with hmn | hnm
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have h := hclosed d
    have hpos : 0 ≤ x ^ (m + d) := pow_nonneg hx0 _
    rw [le_div_iff₀ (by linarith)]
    linarith
  · rw [Finset.Ico_eq_empty_of_le hnm, Finset.sum_empty]
    exact div_nonneg (pow_nonneg hx0 m) (by linarith)

/-- Sum of `(1/2)^i` over the first `N` degrees is at most `2`. -/
private lemma frozenDiff_geom_half (N : ℕ) : ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ i ≤ 2 := by
  rw [Finset.range_eq_Ico]
  calc ∑ i ∈ Finset.Ico 0 N, (1 / 2 : ℝ) ^ i ≤ (1 / 2 : ℝ) ^ 0 / (1 - 1 / 2) :=
        frozenDiff_geom_Ico (by norm_num) (by norm_num) 0 N
    _ = 2 := by norm_num

/-- Geometric bound for an indicator sum over the degrees above `j0`. -/
private lemma frozenDiff_sum_ite_le (j0 N : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (C : ℝ)
    (hC : 0 ≤ C) :
    ∑ r ∈ Finset.range N, (if j0 < r then C * x ^ r else 0) ≤ C * (x ^ (j0 + 1) / (1 - x)) := by
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  have hsub : (Finset.range N).filter (fun r => j0 < r) ⊆ Finset.Ico (j0 + 1) N := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hr ⊢
    omega
  calc C * ∑ r ∈ (Finset.range N).filter (fun r => j0 < r), x ^ r
      ≤ C * ∑ r ∈ Finset.Ico (j0 + 1) N, x ^ r :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun i _ _ => pow_nonneg hx0 i)) hC
    _ ≤ C * (x ^ (j0 + 1) / (1 - x)) :=
        mul_le_mul_of_nonneg_left (frozenDiff_geom_Ico hx0 hx1 (j0 + 1) N) hC

/-- A polynomial factor is absorbed by halving the exponential rate. -/
private lemma frozenDiff_exp_poly_absorb {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ∃ K0 : ℝ, 0 ≤ K0 ∧ ∀ R : ℝ, 0 ≤ R →
      (1 + R) ^ s * Real.exp (-t * R) ≤ K0 * Real.exp (-(t / 2) * R) := by
  have hL : 0 < 2 * s / t := div_pos (by linarith) ht
  refine ⟨Real.exp (t / 2 - s + s * Real.log (2 * s / t)), (Real.exp_pos _).le,
    fun R hR => ?_⟩
  have h1R : (0 : ℝ) < 1 + R := by linarith
  have hlog : Real.log (1 + R) ≤ (1 + R) / (2 * s / t) - 1 + Real.log (2 * s / t) := by
    have h := Real.log_le_sub_one_of_pos (div_pos h1R hL)
    rw [Real.log_div h1R.ne' hL.ne'] at h
    linarith
  have hsL : s * ((1 + R) / (2 * s / t)) = t / 2 + t / 2 * R := by
    have hs0 : s ≠ 0 := hs.ne'
    have ht0 : t ≠ 0 := ht.ne'
    field_simp
    try ring
  have hexp : s * Real.log (1 + R) ≤ t / 2 * R + (t / 2 - s + s * Real.log (2 * s / t)) := by
    have h := mul_le_mul_of_nonneg_left hlog hs.le
    have e1 : s * ((1 + R) / (2 * s / t) - 1 + Real.log (2 * s / t)) =
        s * ((1 + R) / (2 * s / t)) - s + s * Real.log (2 * s / t) := by ring
    rw [e1, hsL] at h
    linarith
  have hpow : (1 + R) ^ s = Real.exp (s * Real.log (1 + R)) := by
    rw [Real.rpow_def_of_pos h1R, mul_comm]
  calc (1 + R) ^ s * Real.exp (-t * R)
      = Real.exp (s * Real.log (1 + R)) * Real.exp (-t * R) := by rw [hpow]
    _ ≤ Real.exp (t / 2 * R + (t / 2 - s + s * Real.log (2 * s / t))) * Real.exp (-t * R) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le
    _ = Real.exp (t / 2 - s + s * Real.log (2 * s / t)) * Real.exp (-(t / 2) * R) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring

private lemma frozenDiff_binAnchor_le {p p' : ℤ} (h : p ≤ p') : binAnchor p ≤ binAnchor p' := by
  have hp : (p : ℝ) ≤ (p' : ℝ) := by exact_mod_cast h
  unfold binAnchor
  exact Real.exp_le_exp.mpr (by linarith)

private lemma frozenDiff_binAnchor_le_two {p p' : ℤ} (h : p' ≤ p + 3) :
    binAnchor p' ≤ 2 * binAnchor p := by
  have hp : (p' : ℝ) ≤ (p : ℝ) + 3 := by exact_mod_cast h
  have h1 : Real.exp ((p' : ℝ) / 16) ≤ Real.exp ((p : ℝ) / 16 + 3 / 16) :=
    Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (3 / 16 : ℝ) ≤ 2 := by
    have := Real.exp_bound_div_one_sub_of_interval' (x := 3 / 16) (by norm_num) (by norm_num)
    linarith [show (1 : ℝ) / (1 - 3 / 16) ≤ 2 by norm_num]
  rw [Real.exp_add] at h1
  unfold binAnchor
  calc Real.exp ((p' : ℝ) / 16) ≤ Real.exp ((p : ℝ) / 16) * Real.exp (3 / 16) := h1
    _ ≤ Real.exp ((p : ℝ) / 16) * 2 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = 2 * Real.exp ((p : ℝ) / 16) := by ring

private lemma frozenDiff_propOuter_le (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (hπ : π ∈ X.prefactors word sign n') :
    propOuter X G word sign n' ≤ 1 / (8 * max 1 (X.fringe_gevrey word sign n' π).choose) := by
  unfold propOuter
  dsimp only
  refine (min_le_left _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans ?_)))
  have hmem : 1 / (8 * max 1 (X.fringe_gevrey word sign n' π).choose) ∈
      (X.prefactors word sign n').image
        (fun π => 1 / (8 * max 1 (X.fringe_gevrey word sign n' π).choose)) :=
    Finset.mem_image_of_mem _ hπ
  exact (Finset.fold_min_le _).mpr (Or.inr ⟨_, hmem, le_refl _⟩)

private lemma frozenDiff_binOrderOuter_le (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool) (n' : ℕ) (p : ℤ) :
    (binOrderOuter X G word sign n' p : ℝ) ≤
      3 / 4 * propOuter X G word sign n' * binAnchor p := by
  unfold binOrderOuter
  exact Nat.floor_le (mul_nonneg (mul_nonneg (by norm_num) (propOuter_pos X G word sign n').le)
    (binAnchor_pos p).le)

private lemma frozenDiff_binOrderOuter_ge (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool) (n' : ℕ) (p : ℤ) :
    3 / 4 * propOuter X G word sign n' * binAnchor p - 1 ≤
      (binOrderOuter X G word sign n' p : ℝ) := by
  unfold binOrderOuter
  have := Nat.lt_floor_add_one (3 / 4 * propOuter X G word sign n' * binAnchor p)
  linarith

private lemma frozenDiff_binOrderOuter_mono (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    {p p' : ℤ} (h : p ≤ p') :
    binOrderOuter X G word sign n' p ≤ binOrderOuter X G word sign n' p' := by
  unfold binOrderOuter
  apply Nat.floor_le_floor
  exact mul_le_mul_of_nonneg_left (frozenDiff_binAnchor_le h)
    (mul_nonneg (by norm_num) (propOuter_pos X G word sign n').le)

/-- Neighbouring frozen outer fringe sums (anchors `binAnchor p ≤ binAnchor p'`, `p' ≤ p + 3`, each at its
own optimal order) differ by an exponentially small amount in the anchor, for small arguments under the
ratio cap at the larger anchor (the fringe fields of the charge data are read only there).

Proof sketch. Let `R := binAnchor p ≤ R' := binAnchor p' ≤ e^{3/16} R ≤ 2 R`, `N := binOrderOuter … p ≤
N' := binOrderOuter … p'` (monotone), `G` from `X.fringe_gevrey` and `(G', c, A, P)` from
`X.fringe_anchor_difference` (`ChargeData.lean:212`). Write the difference as
`∑_{r<N} (fringe r R − fringe r R') z^r − ∑_{r ∈ Ico N N'} fringe r R' z^r`. The tail is at most
`2 G (1/2)^N` (`norm_optimalGevreySum_tail_le`, with `G N' ‖z‖ ≤ 3 G propOuter ≤ 3/8`, the prefactor
membership giving `propOuter ≤ 1/(8 max 1 G)`, as in `norm_frozenOuterFringeSum_le`). In the first sum,
for `r ≤ δ R`, `δ := 1/(8 max 1 G')`, use the anchor difference: `‖·‖ ≤ A G' (4 G' r/R)^r (1 + R)^P e^{-cR}
≤ A G' (1 + R)^P e^{-cR}`; for `r > δ R` use the Gevrey bound on both terms: `≤ 4 G (3/8)^r`, summing to
`≤ 8 G (3/8)^{δ R}`. With `N ≥ (3/4) propOuter R − 1`, all three parts are `≤ Kd e^{-cd R}` for
`cd := min (c/2) (min (δ log (8/3)) ((3/4) propOuter log 2))` and a suitable `Kd` (absorb `(1 + R)^P e^{-cR/2}`
and `δ R + 1` factors by their suprema).
Source: `06-additive.tex:780–781,970–976,1436–1450`. -/
theorem frozenOuterFringeSum_sub_le (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (hπ : π ∈ X.prefactors word sign n') :
    ∃ Kd cd : ℝ, 0 ≤ Kd ∧ 0 < cd ∧
      ∀ (p p' : ℤ), p ≤ p' → p' ≤ p + 3 →
      ∀ (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a) (z : ℂ),
        q ∈ additiveInnerRoom X.threshold X.angle sign → ‖q‖ < binAnchor p →
        ζ ∈ Metric.ball 0 X.radius → w ∈ X.room →
        ‖ζ 0‖ ^ X.denominator * binAnchor p' < 64 * ‖q‖ → 1 ≤ binAnchor p →
        ‖z‖ ≤ 4 / binAnchor p' →
        ‖∑ r ∈ Finset.range (binOrderOuter X G word sign n' p),
              X.fringe word sign n' π r (binAnchor p) q ζ w * z ^ r -
            ∑ r ∈ Finset.range (binOrderOuter X G word sign n' p'),
              X.fringe word sign n' π r (binAnchor p') q ζ w * z ^ r‖ ≤
          Kd * Real.exp (-(cd * binAnchor p)) := by
  obtain ⟨G', c, A, P', hG', hc, hA, hP', hdiff⟩ := X.fringe_anchor_difference word sign n' π
  have hprop := frozenDiff_propOuter_le X G word sign n' π hπ
  have hgev := (X.fringe_gevrey word sign n' π).choose_spec
  generalize (X.fringe_gevrey word sign n' π).choose = G₀ at hprop hgev
  obtain ⟨hG₀, hG₀bd⟩ := hgev
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, propOuter X G word sign n' = P := ⟨_, rfl⟩
  have hPpos : 0 < P := by rw [← hPdef]; exact propOuter_pos X G word sign n'
  rw [hPdef] at hprop
  have hG₀P : G₀ * P ≤ 1 / 8 := by
    have hM : 0 < max 1 G₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hM0 : max 1 G₀ ≠ 0 := hM.ne'
    have h1 : G₀ * P ≤ max 1 G₀ * P := mul_le_mul_of_nonneg_right (le_max_right _ _) hPpos.le
    have h2 : max 1 G₀ * P ≤ max 1 G₀ * (1 / (8 * max 1 G₀)) :=
      mul_le_mul_of_nonneg_left hprop hM.le
    have h3 : max 1 G₀ * (1 / (8 * max 1 G₀)) = 1 / 8 := by
      field_simp
    linarith
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = 1 / (8 * G') := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; exact div_pos one_pos (by linarith)
  have hδG : 8 * G' * δ = 1 := by
    have hG0 : G' ≠ 0 := hG'.ne'
    rw [hδdef]
    field_simp
  obtain ⟨K1, hK1, hK1bd⟩ := frozenDiff_exp_poly_absorb hP' hc
  obtain ⟨cd, hcddef⟩ : ∃ cd : ℝ,
      cd = min (c / 2) (min (δ * -Real.log (3 / 8)) (3 / 4 * P * Real.log 2)) := ⟨_, rfl⟩
  have hL1 : 0 < -Real.log (3 / 8) := by
    have := Real.log_neg (by norm_num : (0 : ℝ) < 3 / 8) (by norm_num : (3 : ℝ) / 8 < 1)
    linarith
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcd1 : cd ≤ c / 2 := by rw [hcddef]; exact min_le_left _ _
  have hcd2 : cd ≤ δ * -Real.log (3 / 8) := by
    rw [hcddef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hcd3 : cd ≤ 3 / 4 * P * Real.log 2 := by
    rw [hcddef]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hcdpos : 0 < cd := by
    rw [hcddef]
    exact lt_min (by linarith) (lt_min (mul_pos hδ hL1) (mul_pos (mul_pos (by norm_num) hPpos) hL2))
  refine ⟨2 * A * G' * K1 + 36 / 5 * G₀, cd, ?_, hcdpos, ?_⟩
  · exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA.le) hG'.le) hK1)
      (mul_nonneg (by norm_num) hG₀.le)
  intro p p' hpp' hp'p q ζ w z hq hqR hζ hw hrat hR1 hz
  have hRpos : 0 < binAnchor p := binAnchor_pos p
  have hR'pos : 0 < binAnchor p' := binAnchor_pos p'
  have hRR' : binAnchor p ≤ binAnchor p' := frozenDiff_binAnchor_le hpp'
  have hR'R : binAnchor p' ≤ 2 * binAnchor p := frozenDiff_binAnchor_le_two hp'p
  have hNN' := frozenDiff_binOrderOuter_mono X G word sign n' hpp'
  have hNup : (binOrderOuter X G word sign n' p : ℝ) ≤ 3 / 4 * P * binAnchor p := by
    rw [← hPdef]; exact frozenDiff_binOrderOuter_le X G word sign n' p
  have hNlo : 3 / 4 * P * binAnchor p - 1 ≤ (binOrderOuter X G word sign n' p : ℝ) := by
    rw [← hPdef]; exact frozenDiff_binOrderOuter_ge X G word sign n' p
  have hN'up : (binOrderOuter X G word sign n' p' : ℝ) ≤ 3 / 4 * P * binAnchor p' := by
    rw [← hPdef]; exact frozenDiff_binOrderOuter_le X G word sign n' p'
  set R := binAnchor p with hRdef
  set R' := binAnchor p' with hR'def
  set N := binOrderOuter X G word sign n' p with hNdef
  set N' := binOrderOuter X G word sign n' p' with hN'def
  have hR0 : 0 ≤ R := hRpos.le
  have hqR' : ‖q‖ < R' := lt_of_lt_of_le hqR hRR'
  have hratR : ‖ζ 0‖ ^ X.denominator * R < 64 * ‖q‖ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hRR' (pow_nonneg (norm_nonneg _) _)) hrat
  have hR'ne : R' ≠ 0 := hR'pos.ne'
  have hEnn : 0 ≤ A * (1 + R) ^ P' * Real.exp (-c * R) * G' :=
    mul_nonneg (mul_nonneg (mul_nonneg hA.le (Real.rpow_nonneg (by linarith) _))
      (Real.exp_pos _).le) hG'.le
  -- the split of the difference at the order `N`
  have hsplit : ∑ r ∈ Finset.range N, X.fringe word sign n' π r R' q ζ w * z ^ r +
      ∑ r ∈ Finset.Ico N N', X.fringe word sign n' π r R' q ζ w * z ^ r =
      ∑ r ∈ Finset.range N', X.fringe word sign n' π r R' q ζ w * z ^ r :=
    Finset.sum_range_add_sum_Ico _ hNN'
  have key : (∑ r ∈ Finset.range N, X.fringe word sign n' π r R q ζ w * z ^ r) -
      ∑ r ∈ Finset.range N', X.fringe word sign n' π r R' q ζ w * z ^ r =
      ∑ r ∈ Finset.range N, (X.fringe word sign n' π r R q ζ w -
          X.fringe word sign n' π r R' q ζ w) * z ^ r -
        ∑ r ∈ Finset.Ico N N', X.fringe word sign n' π r R' q ζ w * z ^ r := by
    rw [← hsplit]
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  -- the bound on the sum of the Gevrey parts, using `G₀ r ‖z‖ ≤ 3/8` for `r ≤ 3/4 P R'`
  have hsmall : ∀ r : ℕ, (r : ℝ) ≤ 3 / 4 * P * R' → G₀ * (r : ℝ) * ‖z‖ ≤ 3 / 8 := by
    intro r hr
    have h1 : G₀ * (r : ℝ) * ‖z‖ ≤ G₀ * (r : ℝ) * (4 / R') :=
      mul_le_mul_of_nonneg_left hz (mul_nonneg hG₀.le (Nat.cast_nonneg r))
    have h2 : G₀ * (r : ℝ) * (4 / R') ≤ G₀ * (3 / 4 * P * R') * (4 / R') :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hG₀.le)
        (div_nonneg (by norm_num) hR'pos.le)
    have h3 : G₀ * (3 / 4 * P * R') * (4 / R') = 3 * (G₀ * P) := by
      field_simp
      try ring
    linarith
  have hterm : ∀ r ∈ Finset.range N,
      ‖(X.fringe word sign n' π r R q ζ w - X.fringe word sign n' π r R' q ζ w) * z ^ r‖ ≤
        A * (1 + R) ^ P' * Real.exp (-c * R) * G' * (1 / 2) ^ r +
          (if ⌊δ * R⌋₊ < r then 2 * G₀ * (3 / 8) ^ r else 0) := by
    intro r hr
    have hrN : (r : ℝ) ≤ 3 / 4 * P * R := by
      have h1 : r ≤ N := (Finset.mem_range.mp hr).le
      exact (Nat.cast_le.mpr h1).trans hNup
    have hrN' : (r : ℝ) ≤ 3 / 4 * P * R' :=
      hrN.trans (mul_le_mul_of_nonneg_left hRR' (mul_nonneg (by norm_num) hPpos.le))
    have hE0 : 0 ≤ A * (1 + R) ^ P' * Real.exp (-c * R) * G' * (1 / 2) ^ r :=
      mul_nonneg hEnn (pow_nonneg (by norm_num) r)
    by_cases hk : ⌊δ * R⌋₊ < r
    · rw [if_pos hk, sub_mul]
      have h1 := frozenDiff_summand_bound (M := 1) (x := 3 / 8) (r := r)
        (c := X.fringe word sign n' π r R q ζ w) (z := z) hG₀.le zero_le_one
        (by rw [one_mul]; exact hG₀bd r R q ζ w hq hqR hζ hw hratR) (hsmall r hrN')
      have h2 := frozenDiff_summand_bound (M := 1) (x := 3 / 8) (r := r)
        (c := X.fringe word sign n' π r R' q ζ w) (z := z) hG₀.le zero_le_one
        (by rw [one_mul]; exact hG₀bd r R' q ζ w hq hqR' hζ hw hrat) (hsmall r hrN')
      rw [one_mul] at h1 h2
      have h3 := norm_sub_le (X.fringe word sign n' π r R q ζ w * z ^ r)
        (X.fringe word sign n' π r R' q ζ w * z ^ r)
      linarith
    · rw [if_neg hk, add_zero]
      have hkr : r ≤ ⌊δ * R⌋₊ := not_lt.mp hk
      have hrδ : (r : ℝ) ≤ δ * R :=
        (Nat.cast_le.mpr hkr).trans (Nat.floor_le (mul_nonneg hδ.le hRpos.le))
      have hdb := hdiff r R R' q ζ w hR1 hRR' hR'R hq hqR hζ hw hrat
      have hc' : ‖X.fringe word sign n' π r R q ζ w - X.fringe word sign n' π r R' q ζ w‖ ≤
          (A * (1 + R) ^ P' * Real.exp (-c * R)) * G' ^ (r + 1) * (r.factorial : ℝ) := by
        have e : (A * (1 + R) ^ P' * Real.exp (-c * R)) * G' ^ (r + 1) * (r.factorial : ℝ) =
            A * G' ^ (r + 1) * (r.factorial : ℝ) * (1 + R) ^ P' * Real.exp (-c * R) := by ring
        rw [e]
        exact hdb
      have hGr : G' * (r : ℝ) * ‖z‖ ≤ 1 / 2 := by
        have h1 : G' * (r : ℝ) ≤ G' * (δ * R) := mul_le_mul_of_nonneg_left hrδ hG'.le
        have h2 : G' * (δ * R) = R / 8 := by linear_combination (R / 8) * hδG
        have h3 : G' * (r : ℝ) * ‖z‖ ≤ G' * (r : ℝ) * (4 / R') :=
          mul_le_mul_of_nonneg_left hz (mul_nonneg hG'.le (Nat.cast_nonneg r))
        have h4 : G' * (r : ℝ) * (4 / R') ≤ (R' / 8) * (4 / R') :=
          mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (by norm_num) hR'pos.le)
        have h5 : (R' / 8) * (4 / R') = 1 / 2 := by
          field_simp
          try ring
        linarith
      have hM : 0 ≤ A * (1 + R) ^ P' * Real.exp (-c * R) :=
        mul_nonneg (mul_nonneg hA.le (Real.rpow_nonneg (by linarith) _)) (Real.exp_pos _).le
      have h1 := frozenDiff_summand_bound (M := A * (1 + R) ^ P' * Real.exp (-c * R)) (x := 1 / 2)
        (c := X.fringe word sign n' π r R q ζ w - X.fringe word sign n' π r R' q ζ w) (z := z)
        (r := r) hG'.le hM hc' hGr
      linarith
  have hsum_low : ∑ r ∈ Finset.range N,
      ‖(X.fringe word sign n' π r R q ζ w - X.fringe word sign n' π r R' q ζ w) * z ^ r‖ ≤
        A * (1 + R) ^ P' * Real.exp (-c * R) * G' * 2 +
          2 * G₀ * ((3 / 8 : ℝ) ^ (⌊δ * R⌋₊ + 1) / (1 - 3 / 8)) := by
    calc ∑ r ∈ Finset.range N,
          ‖(X.fringe word sign n' π r R q ζ w - X.fringe word sign n' π r R' q ζ w) * z ^ r‖
        ≤ ∑ r ∈ Finset.range N, (A * (1 + R) ^ P' * Real.exp (-c * R) * G' * (1 / 2) ^ r +
          (if ⌊δ * R⌋₊ < r then 2 * G₀ * (3 / 8) ^ r else 0)) := Finset.sum_le_sum hterm
      _ = A * (1 + R) ^ P' * Real.exp (-c * R) * G' * ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ r +
          ∑ r ∈ Finset.range N, (if ⌊δ * R⌋₊ < r then 2 * G₀ * (3 / 8) ^ r else 0) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ A * (1 + R) ^ P' * Real.exp (-c * R) * G' * 2 +
          2 * G₀ * ((3 / 8 : ℝ) ^ (⌊δ * R⌋₊ + 1) / (1 - 3 / 8)) :=
        add_le_add (mul_le_mul_of_nonneg_left (frozenDiff_geom_half N) hEnn)
          (frozenDiff_sum_ite_le _ N (x := 3 / 8) (by norm_num) (by norm_num) (2 * G₀)
            (mul_nonneg (by norm_num) hG₀.le))
  have htail : ∑ r ∈ Finset.Ico N N', ‖X.fringe word sign n' π r R' q ζ w * z ^ r‖ ≤
      2 * G₀ * (1 / 2) ^ N := by
    have hterm2 : ∀ r ∈ Finset.Ico N N', ‖X.fringe word sign n' π r R' q ζ w * z ^ r‖ ≤
        G₀ * (1 / 2) ^ r := by
      intro r hr
      have hrN : (r : ℝ) ≤ 3 / 4 * P * R' :=
        (Nat.cast_le.mpr (Finset.mem_Ico.mp hr).2.le).trans hN'up
      have h1 := frozenDiff_summand_bound (M := 1) (x := 1 / 2) (r := r)
        (c := X.fringe word sign n' π r R' q ζ w) (z := z) hG₀.le zero_le_one
        (by rw [one_mul]; exact hG₀bd r R' q ζ w hq hqR' hζ hw hrat)
        ((hsmall r hrN).trans (by norm_num))
      rw [one_mul] at h1
      exact h1
    calc ∑ r ∈ Finset.Ico N N', ‖X.fringe word sign n' π r R' q ζ w * z ^ r‖
        ≤ ∑ r ∈ Finset.Ico N N', G₀ * (1 / 2) ^ r := Finset.sum_le_sum hterm2
      _ = G₀ * ∑ r ∈ Finset.Ico N N', (1 / 2 : ℝ) ^ r := by rw [Finset.mul_sum]
      _ ≤ G₀ * ((1 / 2) ^ N / (1 - 1 / 2)) :=
          mul_le_mul_of_nonneg_left (frozenDiff_geom_Ico (x := 1 / 2) (by norm_num) (by norm_num) N N')
            hG₀.le
      _ = 2 * G₀ * (1 / 2) ^ N := by ring
  -- absorbing the polynomial factor and the exponentials into `exp (-(cd R))`
  have hB1 : (1 + R) ^ P' * Real.exp (-c * R) ≤ K1 * Real.exp (-(cd * R)) := by
    have h := mul_le_mul_of_nonneg_right hcd1 hR0
    have hle : -(c / 2) * R ≤ -(cd * R) := by linarith
    exact (hK1bd R hR0).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) hK1)
  have hB2 : (3 / 8 : ℝ) ^ (⌊δ * R⌋₊ + 1) ≤ Real.exp (-(cd * R)) := by
    have hfl : δ * R ≤ ((⌊δ * R⌋₊ + 1 : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one (δ * R)
      push_cast
      linarith
    have hpow1 : (3 / 8 : ℝ) ^ (⌊δ * R⌋₊ + 1) ≤ (3 / 8 : ℝ) ^ (δ * R) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hfl
    have hpow2 : (3 / 8 : ℝ) ^ (δ * R) = Real.exp (-(δ * -Real.log (3 / 8)) * R) := by
      rw [Real.rpow_def_of_pos (show (0 : ℝ) < 3 / 8 by norm_num)]
      congr 1
      ring
    have hle : -(δ * -Real.log (3 / 8)) * R ≤ -(cd * R) := by
      have := mul_le_mul_of_nonneg_right hcd2 hR0
      linarith
    calc (3 / 8 : ℝ) ^ (⌊δ * R⌋₊ + 1) ≤ (3 / 8 : ℝ) ^ (δ * R) := hpow1
      _ = Real.exp (-(δ * -Real.log (3 / 8)) * R) := hpow2
      _ ≤ Real.exp (-(cd * R)) := Real.exp_le_exp.mpr hle
  have hB3 : (1 / 2 : ℝ) ^ N ≤ 2 * Real.exp (-(cd * R)) := by
    have hhalf : (1 / 2 : ℝ) ^ N = Real.exp (-((N : ℝ) * Real.log 2)) := by
      rw [show -((N : ℝ) * Real.log 2) = (N : ℝ) * Real.log (1 / 2) by
        rw [one_div, Real.log_inv]; ring]
      rw [Real.exp_nat_mul, Real.exp_log (show (0 : ℝ) < 1 / 2 by norm_num)]
    have hle1 : -((N : ℝ) * Real.log 2) ≤ -(3 / 4 * P * R * Real.log 2) + Real.log 2 := by
      have := mul_le_mul_of_nonneg_right hNlo hL2.le
      linarith
    have hle2 : -(3 / 4 * P * R * Real.log 2) ≤ -(cd * R) := by
      have := mul_le_mul_of_nonneg_right hcd3 hR0
      linarith
    rw [hhalf]
    calc Real.exp (-((N : ℝ) * Real.log 2))
        ≤ Real.exp (-(3 / 4 * P * R * Real.log 2) + Real.log 2) := Real.exp_le_exp.mpr hle1
      _ = Real.exp (-(3 / 4 * P * R * Real.log 2)) * 2 := by
          rw [Real.exp_add, Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
      _ ≤ Real.exp (-(cd * R)) * 2 :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle2) (by norm_num)
      _ = 2 * Real.exp (-(cd * R)) := by ring
  have hT1 : A * (1 + R) ^ P' * Real.exp (-c * R) * G' * 2 ≤
      2 * A * G' * K1 * Real.exp (-(cd * R)) := by
    calc A * (1 + R) ^ P' * Real.exp (-c * R) * G' * 2
        = (2 * A * G') * ((1 + R) ^ P' * Real.exp (-c * R)) := by ring
      _ ≤ (2 * A * G') * (K1 * Real.exp (-(cd * R))) :=
          mul_le_mul_of_nonneg_left hB1 (mul_nonneg (mul_nonneg (by norm_num) hA.le) hG'.le)
      _ = 2 * A * G' * K1 * Real.exp (-(cd * R)) := by ring
  have hT2 : 2 * G₀ * ((3 / 8 : ℝ) ^ (⌊δ * R⌋₊ + 1) / (1 - 3 / 8)) ≤
      16 / 5 * G₀ * Real.exp (-(cd * R)) := by
    have h := mul_le_mul_of_nonneg_left hB2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16 / 5) hG₀.le)
    calc 2 * G₀ * ((3 / 8 : ℝ) ^ (⌊δ * R⌋₊ + 1) / (1 - 3 / 8))
        = 16 / 5 * G₀ * (3 / 8 : ℝ) ^ (⌊δ * R⌋₊ + 1) := by ring
      _ ≤ 16 / 5 * G₀ * Real.exp (-(cd * R)) := h
  have hT3 : 2 * G₀ * (1 / 2) ^ N ≤ 4 * G₀ * Real.exp (-(cd * R)) := by
    have h := mul_le_mul_of_nonneg_left hB3 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hG₀.le)
    calc 2 * G₀ * (1 / 2) ^ N ≤ 2 * G₀ * (2 * Real.exp (-(cd * R))) := h
      _ = 4 * G₀ * Real.exp (-(cd * R)) := by ring
  -- assembling the bound
  rw [key]
  refine le_trans (norm_sub_le _ _) (le_trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _)) ?_)
  linarith [hsum_low, htail, hT1, hT2, hT3]

end Hilbert16.AdditiveA
