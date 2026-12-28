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
/-! # The inner replacement of the finite-anchor kernels with the extraction of `h_Q` -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The terms `g^j j! / x^j` decay geometrically from a fixed index once the ratio `g (j+1) / x` stays below `θ`. -/
private lemma fringeInner_pow_factorial_ratio {g x θ L : ℝ} (hg : 0 ≤ g) (hx : 0 < x) (hθ : 0 ≤ θ)
    (hL : g * L ≤ θ * x) (N : ℕ) :
    ∀ k : ℕ, ((N + k : ℕ) : ℝ) ≤ L →
      g ^ (N + k) * ((N + k).factorial : ℝ) / x ^ (N + k) ≤
        (g ^ N * (N.factorial : ℝ) / x ^ N) * θ ^ k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hle : ((N + k : ℕ) : ℝ) ≤ L := by
      have h1 : N + k ≤ N + (k + 1) := by omega
      exact (Nat.cast_le.mpr h1).trans hk
    have hq : g * ((N + (k + 1) : ℕ) : ℝ) ≤ θ * x :=
      (mul_le_mul_of_nonneg_left hk hg).trans hL
    have hratio : g * ((N + (k + 1) : ℕ) : ℝ) / x ≤ θ := by
      rw [div_le_iff₀ hx]; exact hq
    have hnn : 0 ≤ g * ((N + (k + 1) : ℕ) : ℝ) / x :=
      div_nonneg (mul_nonneg hg (Nat.cast_nonneg _)) hx.le
    have hbase : 0 ≤ (g ^ N * (N.factorial : ℝ) / x ^ N) * θ ^ k :=
      mul_nonneg (div_nonneg (mul_nonneg (pow_nonneg hg _) (Nat.cast_nonneg _)) (pow_nonneg hx.le _))
        (pow_nonneg hθ _)
    have e1 : g ^ (N + (k + 1)) * ((N + (k + 1)).factorial : ℝ) / x ^ (N + (k + 1)) =
        (g ^ (N + k) * ((N + k).factorial : ℝ) / x ^ (N + k)) *
          (g * ((N + (k + 1) : ℕ) : ℝ) / x) := by
      have e2 : N + (k + 1) = (N + k) + 1 := by omega
      rw [e2, Nat.factorial_succ]
      push_cast
      ring
    rw [e1, pow_succ θ k]
    calc (g ^ (N + k) * ((N + k).factorial : ℝ) / x ^ (N + k)) *
          (g * ((N + (k + 1) : ℕ) : ℝ) / x)
        ≤ ((g ^ N * (N.factorial : ℝ) / x ^ N) * θ ^ k) * θ :=
          mul_le_mul (ih hle) hratio hnn hbase
      _ = (g ^ N * (N.factorial : ℝ) / x ^ N) * (θ ^ k * θ) := by ring

private lemma fringeInner_two_mul_floor {t : ℝ} (ht : 1 ≤ t) : t ≤ 2 * (⌊t⌋₊ : ℝ) := by
  have h1 : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast ht)
  have h2 : (1 : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast h1
  have h3 := Nat.lt_floor_add_one t
  linarith

private lemma fringeInner_norm_sum_range_sub (f : ℕ → ℂ) (i j : ℕ) :
    ‖(∑ r ∈ Finset.range j, f r) - ∑ r ∈ Finset.range i, f r‖ ≤
      ∑ r ∈ Finset.Ico (min i j) (max i j), ‖f r‖ := by
  rcases le_total i j with hij | hji
  · rw [min_eq_left hij, max_eq_right hij]
    have h := Finset.sum_range_add_sum_Ico f hij
    have e : (∑ r ∈ Finset.range j, f r) - ∑ r ∈ Finset.range i, f r =
        ∑ r ∈ Finset.Ico i j, f r := by
      rw [← h]; ring
    rw [e]
    exact norm_sum_le _ _
  · rw [min_eq_right hji, max_eq_left hji]
    have h := Finset.sum_range_add_sum_Ico f hji
    have e : (∑ r ∈ Finset.range j, f r) - ∑ r ∈ Finset.range i, f r =
        -∑ r ∈ Finset.Ico j i, f r := by
      rw [← h]; ring
    rw [e, norm_neg]
    exact norm_sum_le _ _

private lemma fringeInner_three_quarters_pow (m : ℕ) (L : ℝ) (hL : L ≤ m) :
    (3 / 4 : ℝ) ^ m ≤ Real.exp (-(L / 4)) := by
  have h1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4)) := by
    have := Real.add_one_le_exp (-(1 / 4))
    linarith
  calc (3 / 4 : ℝ) ^ m ≤ (Real.exp (-(1 / 4))) ^ m := pow_le_pow_left₀ (by norm_num) h1 m
    _ = Real.exp ((m : ℝ) * (-(1 / 4))) := (Real.exp_nat_mul _ m).symm
    _ ≤ Real.exp (-(L / 4)) := Real.exp_le_exp.mpr (by linarith)

/-- The partial geometric sums satisfy `(1 - x) * ∑_{i<k} x^i = 1 - x^k`. -/
private lemma fringeInner_mul_geom_range (x : ℝ) (k : ℕ) :
    (1 - x) * ∑ i ∈ Finset.range k, x ^ i = 1 - x ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private lemma fringeInner_geom_two (k : ℕ) : ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ i ≤ 2 := by
  have h := fringeInner_mul_geom_range (1 / 2 : ℝ) k
  have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := pow_nonneg (by norm_num) k
  linarith

private lemma fringeInner_geom_Ico (m n : ℕ) :
    ∑ i ∈ Finset.Ico m n, (3 / 4 : ℝ) ^ i ≤ 4 * (3 / 4 : ℝ) ^ m := by
  rcases le_total m n with hmn | hnm
  · have h : ∑ i ∈ Finset.range m, (3 / 4 : ℝ) ^ i + ∑ i ∈ Finset.Ico m n, (3 / 4 : ℝ) ^ i =
        ∑ i ∈ Finset.range n, (3 / 4 : ℝ) ^ i := Finset.sum_range_add_sum_Ico _ hmn
    have hm := fringeInner_mul_geom_range (3 / 4 : ℝ) m
    have hn := fringeInner_mul_geom_range (3 / 4 : ℝ) n
    have h0 : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ n := pow_nonneg (by norm_num) n
    linarith
  · rw [Finset.Ico_eq_empty_of_le hnm, Finset.sum_empty]
    positivity

/-- A sum of the windowed charge series over two window lengths, both of order `ρ ‖q‖`, differs by an
exponentially small amount. -/
private lemma fringeInner_window_tail {ρ x gg Kc : ℝ} {t : ℕ → ℂ} (hρ : 0 < ρ) (hx : 0 < x)
    (hgg : 0 < gg) (hK : 0 ≤ Kc) (hgρ : gg * ρ ≤ 1 / 8) (hρx : 32 ≤ ρ * x)
    (ht : ∀ j : ℕ, ‖t j‖ ≤ Kc * (gg ^ j * (j.factorial : ℝ) / x ^ j))
    {J₁ J₂ : ℕ} (hJ₁ : (J₁ : ℝ) ≤ 6 * ρ * x) (hJ₂ : (J₂ : ℝ) ≤ ρ * x)
    (hJ₁l : 3 / 64 * ρ * x ≤ (J₁ : ℝ)) (hJ₂l : 3 / 64 * ρ * x ≤ (J₂ : ℝ)) :
    ‖(∑ j ∈ Finset.range J₁, t j) - ∑ j ∈ Finset.range J₂, t j‖ ≤
      4 * Kc * Real.exp (-(3 / 256 * ρ * x)) := by
  have hmx : ((max J₂ J₁ : ℕ) : ℝ) ≤ 6 * ρ * x := by
    rw [Nat.cast_max]
    exact max_le (by linarith) hJ₁
  have hmn : 3 / 64 * ρ * x ≤ ((min J₂ J₁ : ℕ) : ℝ) := by
    rw [Nat.cast_min]
    exact le_min hJ₂l hJ₁l
  have hgL : gg * (6 * ρ * x) ≤ 3 / 4 * x := by
    nlinarith [mul_le_mul_of_nonneg_right hgρ hx.le]
  have hterm : ∀ r ∈ Finset.Ico (min J₂ J₁) (max J₂ J₁), ‖t r‖ ≤ Kc * (3 / 4 : ℝ) ^ r := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    have hrL : ((0 + r : ℕ) : ℝ) ≤ 6 * ρ * x := by
      have h1 : ((r : ℕ) : ℝ) ≤ ((max J₂ J₁ : ℕ) : ℝ) := Nat.cast_le.mpr hr.2.le
      simpa using h1.trans hmx
    have key : gg ^ r * (r.factorial : ℝ) / x ^ r ≤ (3 / 4 : ℝ) ^ r := by
      have h := fringeInner_pow_factorial_ratio (g := gg) (x := x) (θ := 3 / 4) (L := 6 * ρ * x)
        hgg.le hx (by norm_num) hgL 0 r hrL
      simpa using h
    exact (ht r).trans (mul_le_mul_of_nonneg_left key hK)
  have hsum : ∑ r ∈ Finset.Ico (min J₂ J₁) (max J₂ J₁), ‖t r‖ ≤
      Kc * (4 * (3 / 4 : ℝ) ^ min J₂ J₁) := by
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (fringeInner_geom_Ico _ _) hK
  have hexp := fringeInner_three_quarters_pow (min J₂ J₁) (3 / 64 * ρ * x) hmn
  have hfin : -(3 / 64 * ρ * x / 4) = -(3 / 256 * ρ * x) := by ring
  rw [hfin] at hexp
  calc ‖(∑ j ∈ Finset.range J₁, t j) - ∑ j ∈ Finset.range J₂, t j‖
      ≤ ∑ r ∈ Finset.Ico (min J₂ J₁) (max J₂ J₁), ‖t r‖ :=
        fringeInner_norm_sum_range_sub t J₂ J₁
    _ ≤ Kc * (4 * (3 / 4 : ℝ) ^ min J₂ J₁) := hsum
    _ ≤ Kc * (4 * Real.exp (-(3 / 256 * ρ * x))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by norm_num)) hK
    _ = 4 * Kc * Real.exp (-(3 / 256 * ρ * x)) := by ring

/-- Bound of one windowed charge term by the coefficient bound of the charge series. -/
private lemma fringeInner_formal_term (Cs : ℝ)
    (hCs : ∀ (R M : ℝ) (coeff : (Fin 5 → ℕ) → ℂ) (ζ : Fin 5 → ℂ), 0 < R → 0 ≤ M →
      (∀ κ, ‖coeff κ‖ ≤ M / (2 * R) ^ (∑ i, κ i)) → (∀ i, ‖ζ i‖ ≤ R) →
      ‖chargeSeries coeff ζ‖ ≤ Cs * M)
    (R gg x : ℝ) (hR : 0 < R) (hgg : 0 ≤ gg) (hx : 0 < x) (jQ jq : ℕ)
    (coeff : (Fin 5 → ℕ) → ℂ)
    (hc : ∀ κ, ‖coeff κ‖ ≤
      gg ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) / (2 * R) ^ (∑ i, κ i))
    (ζ : Fin 5 → ℂ) (hζ : ∀ i, ‖ζ i‖ ≤ R) (q : ℂ) (hq : ‖q‖ = x) :
    ‖chargeSeries coeff ζ * q⁻¹ ^ jq‖ ≤
      Cs * gg ^ (jQ + 1) * (jQ.factorial : ℝ) * (gg ^ jq * (jq.factorial : ℝ) / x ^ jq) := by
  have hM : 0 ≤ gg ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) :=
    mul_nonneg (mul_nonneg (pow_nonneg hgg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have h1 := hCs R _ coeff ζ hR hM hc hζ
  rw [norm_mul, norm_pow, norm_inv, hq]
  have hpow : gg ^ (jQ + jq + 1) = gg ^ (jQ + 1) * gg ^ jq := by ring
  calc ‖chargeSeries coeff ζ‖ * x⁻¹ ^ jq
      ≤ (Cs * (gg ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ))) * x⁻¹ ^ jq :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg (inv_nonneg.mpr hx.le) _)
    _ = Cs * gg ^ (jQ + 1) * (jQ.factorial : ℝ) * (gg ^ jq * (jq.factorial : ℝ) / x ^ jq) := by
        rw [inv_pow, hpow]; ring

private lemma fringeInner_tri {a b c : ℂ} {u v : ℝ} (h1 : ‖a - b‖ ≤ u) (h2 : ‖b - c‖ ≤ v) :
    ‖a - c‖ ≤ u + v := by
  have e : a - c = (a - b) + (b - c) := by ring
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

private lemma fringeInner_mul_le_eighth {g p : ℝ} (hg : 0 < g) (hp : p ≤ 1 / (8 * max 1 g)) :
    g * p ≤ 1 / 8 := by
  have hm : 0 < max 1 g := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h1 : p * (8 * max 1 g) ≤ 1 := (le_div_iff₀ (by linarith)).mp hp
  rcases le_total 0 p with hp0 | hp0
  · nlinarith [mul_le_mul_of_nonneg_right (le_max_right 1 g) hp0]
  · nlinarith [mul_nonneg hg.le (neg_nonneg.mpr hp0)]

private lemma fringeInner_propInner_pos (X : AdditiveChargeData K model) (word : List (Fin a))
    (sign : Bool) (n' : ℕ) : 0 < propInner X word sign n' := by
  classical
  unfold propInner
  dsimp only
  refine lt_min (by norm_num) ?_
  have key : ∀ s : Finset ℝ, (∀ r ∈ s, 0 < r) → 0 < s.fold min 1 id := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; norm_num
    | insert a s _ ih =>
        intro hs
        rw [Finset.fold_insert_idem]
        exact lt_min (hs a (Finset.mem_insert_self a s))
          (ih fun r hr => hs r (Finset.mem_insert_of_mem hr))
  apply key
  intro r hr
  obtain ⟨π', _, rfl⟩ := Finset.mem_image.mp hr
  exact lt_min (X.inner_formal word sign n' π').choose_spec.choose_spec.2.1
    (div_pos one_pos (mul_pos (by norm_num) (lt_of_lt_of_le one_pos (le_max_left _ _))))

private lemma fringeInner_propInner_le_formal (X : AdditiveChargeData K model) (word : List (Fin a))
    (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (hπ : π ∈ X.prefactors word sign n') :
    propInner X word sign n' ≤ 1 / (8 * max 1 (X.formal_bound word sign n' π).choose) := by
  classical
  unfold propInner
  dsimp only
  refine (min_le_right _ _).trans ?_
  have hmem : min (X.inner_formal word sign n' π).choose_spec.choose
      (1 / (8 * max 1 (X.formal_bound word sign n' π).choose)) ∈
        (X.prefactors word sign n').image fun π' =>
          min (X.inner_formal word sign n' π').choose_spec.choose
            (1 / (8 * max 1 (X.formal_bound word sign n' π').choose)) :=
    Finset.mem_image_of_mem _ hπ
  exact ((Finset.fold_min_le _).mpr (Or.inr ⟨_, hmem, le_refl _⟩)).trans (min_le_right _ _)

private lemma fringeInner_propInner_le_inner (X : AdditiveChargeData K model) (word : List (Fin a))
    (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (hπ : π ∈ X.prefactors word sign n') :
    propInner X word sign n' ≤ (X.inner_formal word sign n' π).choose_spec.choose := by
  classical
  unfold propInner
  dsimp only
  refine (min_le_right _ _).trans ?_
  have hmem : min (X.inner_formal word sign n' π).choose_spec.choose
      (1 / (8 * max 1 (X.formal_bound word sign n' π).choose)) ∈
        (X.prefactors word sign n').image fun π' =>
          min (X.inner_formal word sign n' π').choose_spec.choose
            (1 / (8 * max 1 (X.formal_bound word sign n' π').choose)) :=
    Finset.mem_image_of_mem _ hπ
  exact ((Finset.fold_min_le _).mpr (Or.inr ⟨_, hmem, le_refl _⟩)).trans (min_le_left _ _)

private lemma fringeInner_propOuter_le (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (hπ : π ∈ X.prefactors word sign n') :
    propOuter X G word sign n' ≤ 1 / (8 * max 1 (X.fringe_gevrey word sign n' π).choose) := by
  classical
  unfold propOuter
  dsimp only
  refine (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_left _ _).trans ?_)))
  have hmem : 1 / (8 * max 1 (X.fringe_gevrey word sign n' π).choose) ∈
      (X.prefactors word sign n').image fun π' =>
        1 / (8 * max 1 (X.fringe_gevrey word sign n' π').choose) :=
    Finset.mem_image_of_mem _ hπ
  exact (Finset.fold_min_le _).mpr (Or.inr ⟨_, hmem, le_refl _⟩)

/-- Splitting an outer sum at `N` and bounding the two pieces. -/
private lemma fringeInner_split_norm (U I qi : ℂ) (fr : ℕ → ℂ) (cs : ℕ → ℕ → ℂ) (N J J' : ℕ)
    (hNJ : N ≤ J) (M : ℝ) (hM : 0 ≤ M) (hU : ‖U‖ ≤ M) (hI : ‖I‖ ≤ 1) (Kb T : ℕ → ℝ) (E B : ℝ)
    (hK : ∀ r, ‖fr r - ∑ j ∈ Finset.range J', cs r j * qi ^ j‖ ≤ Kb r * E)
    (hT : ∀ r, ‖fr r * I ^ r‖ ≤ T r) (hTB : ∑ r ∈ Finset.Ico N J, T r ≤ B) :
    ‖U * (∑ r ∈ Finset.range J, fr r * I ^ r) -
        U * (∑ r ∈ Finset.range N, ∑ j ∈ Finset.range J', cs r j * I ^ r * qi ^ j)‖ ≤
      M * ((∑ r ∈ Finset.range N, Kb r) * E + B) := by
  have hinner : ∀ r ∈ Finset.range N, ∑ j ∈ Finset.range J', cs r j * I ^ r * qi ^ j =
      I ^ r * ∑ j ∈ Finset.range J', cs r j * qi ^ j := by
    intro r _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl hinner]
  have hsplitJ : ∑ r ∈ Finset.range J, fr r * I ^ r =
      (∑ r ∈ Finset.range N, fr r * I ^ r) + ∑ r ∈ Finset.Ico N J, fr r * I ^ r :=
    (Finset.sum_range_add_sum_Ico _ hNJ).symm
  have hAD : ∑ r ∈ Finset.range N, (fr r - ∑ j ∈ Finset.range J', cs r j * qi ^ j) * I ^ r =
      (∑ r ∈ Finset.range N, fr r * I ^ r) -
        ∑ r ∈ Finset.range N, I ^ r * ∑ j ∈ Finset.range J', cs r j * qi ^ j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  have hkey : U * (∑ r ∈ Finset.range J, fr r * I ^ r) -
      U * (∑ r ∈ Finset.range N, I ^ r * ∑ j ∈ Finset.range J', cs r j * qi ^ j) =
      U * ((∑ r ∈ Finset.range N, (fr r - ∑ j ∈ Finset.range J', cs r j * qi ^ j) * I ^ r) +
        ∑ r ∈ Finset.Ico N J, fr r * I ^ r) := by
    rw [hAD, hsplitJ]; ring
  rw [hkey, norm_mul]
  have h1 : ‖∑ r ∈ Finset.range N, (fr r - ∑ j ∈ Finset.range J', cs r j * qi ^ j) * I ^ r‖ ≤
      (∑ r ∈ Finset.range N, Kb r) * E := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hI)).trans (hK r)
  have h2 : ‖∑ r ∈ Finset.Ico N J, fr r * I ^ r‖ ≤ B :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun r _ => hT r).trans hTB)
  have h4 := (norm_add_le
    (∑ r ∈ Finset.range N, (fr r - ∑ j ∈ Finset.range J', cs r j * qi ^ j) * I ^ r)
    (∑ r ∈ Finset.Ico N J, fr r * I ^ r)).trans (add_le_add h1 h2)
  exact (mul_le_mul_of_nonneg_right hU (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left h4 hM)

/-- The finite-anchor kernel of a primary inner clock in the outer bin `p` and the inner-binned formal kernel of outer
order `N` in the inner bin `p'` differ by `C (1 + ‖y.1‖)^κc (e^{-c |q|} + (binAnchor p)^{-N})` at the points of the fringe room
of `p` in the middle room where the inverse outer clock is at most `4 / binAnchor p`, the inverse inner clock of the slots is
`q⁻¹`, the inner clock `q` is large, the inner bin anchor is within the factor `8` of `|q|` and `N` is at most the outer
optimal order of the bin `p`.

Proof sketch: split the outer sum `Σ_{jQ < binOrderOuter p}` of the fringe kernel at `N`. For `jQ < N` compare each
`X.fringe … jQ (binAnchor p) q ζ w` with `Σ_{jq < binOrderInner p'} chargeSeries (formal … jQ jq ·) ζ q⁻¹^jq` exactly as in
`additiveFringe_doubleFormal_bound` (`P1P2KernelBound.lean`: `X.inner_formal` at a common proportion and the formal Gevrey tail,
`hinv`), giving `C e^{-c ‖q‖}` after the finite sum over `jQ < N` (`‖invClockQ‖ ≤ 4/binAnchor p ≤ 1` for large anchors, or keep
`(1 + ‖y.1‖)^{d N}`). The tail `Σ_{N ≤ jQ < binOrderOuter p} X.fringe … jQ … · invClockQ^jQ`: by `X.fringe_gevrey` the terms are
at most `G^(jQ+1) jQ! (4/binAnchor p)^jQ`, whose consecutive ratio `G (jQ + 1) 4 / binAnchor p ≤ 1/2` for
`jQ < binOrderOuter p ≤ (3/4) propOuter binAnchor p` (`propOuter ≤ 1/(8 max 1 G)`, as in `norm_frozenOuterFringeSum_le`), so the
tail is at most `2 G^(N+1) N! 4^N (binAnchor p)^{-N}`. The unit `U` is bounded on the middle room
(`exists_largePrefactorUnit_bound`). Source: `06-additive.tex:1366–1400`. -/
theorem additiveFringe_innerFormal_bound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (hπ : π ∈ X.prefactors word sign n') (uExp vExp N : ℕ) :
    ∃ C c κc Q₀ : ℝ, 0 ≤ C ∧ 0 < c ∧ 0 ≤ κc ∧
      ∀ (y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)) (p p' : ℤ),
        (y.1, y.2.2) ∈ additiveGeomMidRoom hmodel X G →
        y ∈ additiveFringeRoomPrim hmodel X G sign p →
        ‖invClockQ hmodel X G (y.1, y.2.2)‖ ≤ 4 / binAnchor p →
        invClockInner X G (y.1, y.2.2) = (y.2.1)⁻¹ →
        Q₀ ≤ ‖y.2.1‖ → (1 / 8) * ‖y.2.1‖ ≤ binAnchor p' → binAnchor p' ≤ 8 * ‖y.2.1‖ →
        N ≤ binOrderOuter X G word sign n' p →
        ‖additivePrefix_largeFringeKernel hmodel X G word sign n' π r0 uExp vExp p y -
            additivePrefix_innerFormalKernel hmodel X G word sign n' π r0 uExp vExp N p' y‖ ≤
          C * (1 + ‖y.1‖) ^ κc * (Real.exp (-(c * ‖y.2.1‖)) + (binAnchor p)⁻¹ ^ N) := by
  classical
  obtain ⟨Cs, hCs1, hCs⟩ := exists_chargeSeries_norm_bound 5
  obtain ⟨Mu, hMu0, hMu⟩ := exists_largePrefactorUnit_bound hmodel X G r0 π uExp vExp
  have hCs0 : 0 ≤ Cs := by linarith
  obtain ⟨g₀, hg₀⟩ : ∃ g : ℝ, g = (X.fringe_gevrey word sign n' π).choose := ⟨_, rfl⟩
  obtain ⟨g₂, hg₂⟩ : ∃ g : ℝ, g = (X.formal_bound word sign n' π).choose := ⟨_, rfl⟩
  have hg₀pos : 0 < g₀ := by
    rw [hg₀]; exact (X.fringe_gevrey word sign n' π).choose_spec.1
  have hg₂pos : 0 < g₂ := by
    rw [hg₂]; exact (X.formal_bound word sign n' π).choose_spec.1
  have hfr : ∀ (j : ℕ) (R : ℝ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      q ∈ additiveInnerRoom X.threshold X.angle sign → ‖q‖ < R → ζ ∈ Metric.ball 0 X.radius →
        w ∈ X.room → ‖ζ 0‖ ^ X.denominator * R < 64 * ‖q‖ →
        ‖X.fringe word sign n' π j R q ζ w‖ ≤ g₀ ^ (j + 1) * (j.factorial : ℝ) := by
    rw [hg₀]; exact (X.fringe_gevrey word sign n' π).choose_spec.2
  have hfb : ∀ (jQ jq : ℕ) (κ : Fin 5 → ℕ), ∀ w ∈ X.room,
      ‖X.formal word sign n' π jQ jq κ w‖ ≤
        g₂ ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
          (2 * X.radius) ^ (∑ i, κ i) := by
    rw [hg₂]; exact (X.formal_bound word sign n' π).choose_spec.2
  obtain ⟨ρ, hρ⟩ : ∃ r : ℝ, r = propInner X word sign n' := ⟨_, rfl⟩
  have hρpos : 0 < ρ := by rw [hρ]; exact fringeInner_propInner_pos X word sign n'
  have hρ2 : ρ ≤ (X.inner_formal word sign n' π).choose_spec.choose := by
    rw [hρ]; exact fringeInner_propInner_le_inner X word sign n' π hπ
  have hρ1 : ρ ≤ 1 / (8 * max 1 g₂) := by
    rw [hρ, hg₂]; exact fringeInner_propInner_le_formal X word sign n' π hπ
  have hg₂ρ : g₂ * ρ ≤ 1 / 8 := fringeInner_mul_le_eighth hg₂pos hρ1
  obtain ⟨decay, constant, hdec, hconst, hinn⟩ :=
    (X.inner_formal word sign n' π).choose_spec.choose_spec.2.2 ρ hρpos hρ2
  have hGi : 0 < (X.inner_formal word sign n' π).choose :=
    (X.inner_formal word sign n' π).choose_spec.choose_spec.1
  have hgP : g₀ * propOuter X G word sign n' ≤ 1 / 8 := by
    rw [hg₀]
    exact fringeInner_mul_le_eighth (X.fringe_gevrey word sign n' π).choose_spec.1
      (fringeInner_propOuter_le X G word sign n' π hπ)
  obtain ⟨Kf, hKf⟩ : ∃ Kf : ℕ → ℝ, ∀ r : ℕ, Kf r =
      constant * (X.inner_formal word sign n' π).choose ^ (r + 1) * (r.factorial : ℝ) +
        4 * (Cs * g₂ ^ (r + 1) * (r.factorial : ℝ)) :=
    ⟨fun r => constant * (X.inner_formal word sign n' π).choose ^ (r + 1) * (r.factorial : ℝ) +
      4 * (Cs * g₂ ^ (r + 1) * (r.factorial : ℝ)), fun r => rfl⟩
  have hKf_nonneg : ∀ r : ℕ, 0 ≤ Kf r := by
    intro r
    rw [hKf r]
    exact add_nonneg
      (mul_nonneg (mul_nonneg hconst.le (pow_nonneg hGi.le _)) (Nat.cast_nonneg _))
      (mul_nonneg (by norm_num)
        (mul_nonneg (mul_nonneg hCs0 (pow_nonneg hg₂pos.le _)) (Nat.cast_nonneg _)))
  obtain ⟨C2, hC2⟩ : ∃ c2 : ℝ, c2 = 2 * g₀ ^ (N + 1) * (N.factorial : ℝ) * 4 ^ N := ⟨_, rfl⟩
  have hC2nn : 0 ≤ C2 := by
    rw [hC2]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hg₀pos.le _))
      (Nat.cast_nonneg _)) (pow_nonneg (by norm_num) _)
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = min decay (3 / 256 * ρ) := ⟨_, rfl⟩
  have hcpos : 0 < c := by rw [hcdef]; exact lt_min hdec (by linarith)
  have hc1 : c ≤ decay := by rw [hcdef]; exact min_le_left _ _
  have hc2 : c ≤ 3 / 256 * ρ := by rw [hcdef]; exact min_le_right _ _
  obtain ⟨Ctot, hCtot⟩ : ∃ C : ℝ, C = Mu * ((∑ r ∈ Finset.range N, Kf r) + C2) := ⟨_, rfl⟩
  refine ⟨Ctot, c, 0, max 4 (32 / ρ), ?_, hcpos, le_rfl, ?_⟩
  · rw [hCtot]
    exact mul_nonneg hMu0 (add_nonneg (Finset.sum_nonneg fun r _ => hKf_nonneg r) hC2nn)
  intro y p p' hmid hy hI hq hQ₀ hb1 hb2 hN
  simp only [additivePrefix_largeFringeKernel, additivePrefix_innerFormalKernel]
  rw [hq]
  have hmemq : y.2.1 ∈ additiveInnerRoom X.threshold X.angle sign := hy.2.1
  have hbA : ‖y.2.1‖ < binAnchor p := hy.2.2.1
  have hratio : ‖additiveSmallArgs hmodel X G (y.1, y.2.2) 0‖ ^ X.denominator * binAnchor p <
      64 * ‖y.2.1‖ := hy.2.2.2
  have hζ : ‖additiveSmallArgs hmodel X G (y.1, y.2.2)‖ ≤ 3 / 4 * X.radius := hmid.2.2.2
  have hRpos : 0 < X.radius := X.radius_positive
  have hζball : additiveSmallArgs hmodel X G (y.1, y.2.2) ∈ Metric.ball 0 X.radius := by
    rw [mem_ball_zero_iff]; linarith
  have hζi : ∀ i, ‖additiveSmallArgs hmodel X G (y.1, y.2.2) i‖ ≤ X.radius := fun i =>
    ((norm_le_pi_norm _ i).trans hζ).trans (by linarith)
  have hroom : chartBoundedOrd G y.2.2 ∈ X.room := by
    have hordmem : y.2.2 ∈ additiveGeomOrdDomain X G := by
      unfold additiveGeomOrdDomain
      exact Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) hmid.1
    exact (additiveGeomOrdDomain_subset_target X G hordmem).1.2
  set ζ := additiveSmallArgs hmodel X G (y.1, y.2.2) with hζdef
  set w := chartBoundedOrd G y.2.2 with hwdef
  set q := y.2.1 with hqdef
  set I := invClockQ hmodel X G (y.1, y.2.2) with hIdef
  set U := largePrefactorUnit hmodel X G r0 π uExp vExp (y.1, y.2.2) with hUdef
  have hx0 : 0 < ‖q‖ := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hQ₀)
  have hQ4 : (4 : ℝ) ≤ ‖q‖ := (le_max_left _ _).trans hQ₀
  have hQ32 : 32 / ρ ≤ ‖q‖ := (le_max_right _ _).trans hQ₀
  have hρx : 32 ≤ ρ * ‖q‖ := by
    have h := (div_le_iff₀ hρpos).mp hQ32
    linarith
  have hbA4 : (4 : ℝ) < binAnchor p := lt_of_le_of_lt hQ4 hbA
  have hI1 : ‖I‖ ≤ 1 := hI.trans ((div_le_one (binAnchor_pos p)).mpr hbA4.le)
  have hJ''u : ((⌊ρ * ‖q‖⌋₊ : ℕ) : ℝ) ≤ ρ * ‖q‖ :=
    Nat.floor_le (mul_nonneg hρpos.le (norm_nonneg _))
  have hJ''2 : ρ * ‖q‖ ≤ 2 * ((⌊ρ * ‖q‖⌋₊ : ℕ) : ℝ) := fringeInner_two_mul_floor (by linarith)
  have hJ''l : 3 / 64 * ρ * ‖q‖ ≤ ((⌊ρ * ‖q‖⌋₊ : ℕ) : ℝ) := by linarith
  have hbinp_nn : 0 ≤ 3 / 4 * ρ * binAnchor p' :=
    mul_nonneg (mul_nonneg (by norm_num) hρpos.le) (binAnchor_pos p').le
  have hρb1 : ρ * (1 / 8 * ‖q‖) ≤ ρ * binAnchor p' := mul_le_mul_of_nonneg_left hb1 hρpos.le
  have hρb2 : ρ * binAnchor p' ≤ ρ * (8 * ‖q‖) := mul_le_mul_of_nonneg_left hb2 hρpos.le
  have hy1 : 1 ≤ 3 / 4 * ρ * binAnchor p' := by linarith
  have hJ'u : ((binOrderInner X word sign n' p' : ℕ) : ℝ) ≤ 6 * ρ * ‖q‖ := by
    have h := Nat.floor_le hbinp_nn
    unfold binOrderInner
    rw [← hρ]
    linarith
  have hJ'l : 3 / 64 * ρ * ‖q‖ ≤ ((binOrderInner X word sign n' p' : ℕ) : ℝ) := by
    have h := fringeInner_two_mul_floor hy1
    unfold binOrderInner
    rw [← hρ]
    linarith
  have hbA0 : binAnchor p ≠ 0 := (binAnchor_pos p).ne'
  have hJu : ((binOrderOuter X G word sign n' p : ℕ) : ℝ) ≤
      3 / 4 * propOuter X G word sign n' * binAnchor p := by
    unfold binOrderOuter
    exact Nat.floor_le (mul_nonneg (mul_nonneg (by norm_num) (propOuter_pos X G word sign n').le)
      (binAnchor_pos p).le)
  have hLJ : g₀ * ((binOrderOuter X G word sign n' p : ℕ) : ℝ) ≤ 1 / 2 * (binAnchor p / 4) := by
    calc g₀ * ((binOrderOuter X G word sign n' p : ℕ) : ℝ)
        ≤ g₀ * (3 / 4 * propOuter X G word sign n' * binAnchor p) :=
          mul_le_mul_of_nonneg_left hJu hg₀pos.le
      _ = 3 / 4 * (g₀ * propOuter X G word sign n') * binAnchor p := by ring
      _ ≤ 3 / 4 * (1 / 8) * binAnchor p :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgP (by norm_num))
            (binAnchor_pos p).le
      _ ≤ 1 / 2 * (binAnchor p / 4) := by linarith [binAnchor_pos p]
  have hbA4pos : 0 < binAnchor p / 4 := div_pos (binAnchor_pos p) (by norm_num)
  have hw : ∑ r ∈ Finset.Ico N (binOrderOuter X G word sign n' p),
      g₀ ^ r * (r.factorial : ℝ) / (binAnchor p / 4) ^ r ≤
        2 * (g₀ ^ N * (N.factorial : ℝ) / (binAnchor p / 4) ^ N) := by
    rw [Finset.sum_Ico_eq_sum_range]
    calc ∑ k ∈ Finset.range (binOrderOuter X G word sign n' p - N),
          g₀ ^ (N + k) * ((N + k).factorial : ℝ) / (binAnchor p / 4) ^ (N + k)
        ≤ ∑ k ∈ Finset.range (binOrderOuter X G word sign n' p - N),
          (g₀ ^ N * (N.factorial : ℝ) / (binAnchor p / 4) ^ N) * (1 / 2 : ℝ) ^ k := by
          apply Finset.sum_le_sum
          intro k hk
          rw [Finset.mem_range] at hk
          have hk' : ((N + k : ℕ) : ℝ) ≤ ((binOrderOuter X G word sign n' p : ℕ) : ℝ) := by
            exact_mod_cast (by omega : N + k ≤ binOrderOuter X G word sign n' p)
          exact fringeInner_pow_factorial_ratio hg₀pos.le hbA4pos (by norm_num) hLJ N k hk'
      _ = (g₀ ^ N * (N.factorial : ℝ) / (binAnchor p / 4) ^ N) *
          ∑ k ∈ Finset.range (binOrderOuter X G word sign n' p - N), (1 / 2 : ℝ) ^ k := by
          rw [Finset.mul_sum]
      _ ≤ (g₀ ^ N * (N.factorial : ℝ) / (binAnchor p / 4) ^ N) * 2 :=
          mul_le_mul_of_nonneg_left (fringeInner_geom_two _)
            (div_nonneg (mul_nonneg (pow_nonneg hg₀pos.le _) (Nat.cast_nonneg _))
              (pow_nonneg hbA4pos.le _))
      _ = 2 * (g₀ ^ N * (N.factorial : ℝ) / (binAnchor p / 4) ^ N) := mul_comm _ _
  have hid : g₀ * (2 * (g₀ ^ N * (N.factorial : ℝ) / (binAnchor p / 4) ^ N)) =
      C2 * (binAnchor p)⁻¹ ^ N := by
    rw [hC2, div_pow, inv_pow]
    field_simp
    ring
  have hTB : ∑ r ∈ Finset.Ico N (binOrderOuter X G word sign n' p),
      g₀ * (g₀ ^ r * (r.factorial : ℝ) / (binAnchor p / 4) ^ r) ≤ C2 * (binAnchor p)⁻¹ ^ N := by
    rw [← Finset.mul_sum]
    calc g₀ * ∑ r ∈ Finset.Ico N (binOrderOuter X G word sign n' p),
          g₀ ^ r * (r.factorial : ℝ) / (binAnchor p / 4) ^ r
        ≤ g₀ * (2 * (g₀ ^ N * (N.factorial : ℝ) / (binAnchor p / 4) ^ N)) :=
          mul_le_mul_of_nonneg_left hw hg₀pos.le
      _ = C2 * (binAnchor p)⁻¹ ^ N := hid
  have hFS : ∀ r : ℕ,
      ‖X.fringe word sign n' π r (binAnchor p) q ζ w -
        ∑ j ∈ Finset.range (binOrderInner X word sign n' p'),
          chargeSeries (fun κ => X.formal word sign n' π r j κ w) ζ * q⁻¹ ^ j‖ ≤
        Kf r * Real.exp (-(c * ‖q‖)) := by
    intro r
    have hF2 := hinn r (binAnchor p) q ζ w hmemq hbA hζball hroom hratio _ hJ''2 hJ''u
    have hW := fringeInner_window_tail
      (t := fun j => chargeSeries (fun κ => X.formal word sign n' π r j κ w) ζ * q⁻¹ ^ j)
      hρpos hx0 hg₂pos (mul_nonneg (mul_nonneg hCs0 (pow_nonneg hg₂pos.le _)) (Nat.cast_nonneg _))
      hg₂ρ hρx
      (fun j => fringeInner_formal_term Cs hCs X.radius g₂ ‖q‖ X.radius_positive hg₂pos.le hx0 r j
        (fun κ => X.formal word sign n' π r j κ w) (fun κ => hfb r j κ w hroom) ζ hζi q rfl)
      hJ'u hJ''u hJ'l hJ''l
    have hW' := hW
    rw [norm_sub_rev] at hW'
    have htri := fringeInner_tri hF2 hW'
    refine le_trans htri ?_
    have hA0 : 0 ≤ constant * (X.inner_formal word sign n' π).choose ^ (r + 1) * (r.factorial : ℝ) :=
      mul_nonneg (mul_nonneg hconst.le (pow_nonneg hGi.le _)) (Nat.cast_nonneg _)
    have hB0 : 0 ≤ 4 * (Cs * g₂ ^ (r + 1) * (r.factorial : ℝ)) :=
      mul_nonneg (by norm_num)
        (mul_nonneg (mul_nonneg hCs0 (pow_nonneg hg₂pos.le _)) (Nat.cast_nonneg _))
    have e1 : Real.exp (-(decay * ‖q‖)) ≤ Real.exp (-(c * ‖q‖)) :=
      Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hc1 hx0.le])
    have e2 : Real.exp (-(3 / 256 * ρ * ‖q‖)) ≤ Real.exp (-(c * ‖q‖)) :=
      Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hc2 hx0.le])
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left e1 hA0)
      (mul_le_mul_of_nonneg_left e2 hB0)) (le_of_eq ?_)
    rw [hKf r]; ring
  have hFI : ∀ r : ℕ, ‖X.fringe word sign n' π r (binAnchor p) q ζ w * I ^ r‖ ≤
      g₀ * (g₀ ^ r * (r.factorial : ℝ) / (binAnchor p / 4) ^ r) := by
    intro r
    rw [norm_mul, norm_pow]
    have h1 := hfr r (binAnchor p) q ζ w hmemq hbA hζball hroom hratio
    have h2 : ‖I‖ ^ r ≤ (4 / binAnchor p) ^ r := pow_le_pow_left₀ (norm_nonneg _) hI r
    have h3 : (4 / binAnchor p) ^ r = 1 / (binAnchor p / 4) ^ r := by
      rw [one_div, ← inv_pow, inv_div]
    calc ‖X.fringe word sign n' π r (binAnchor p) q ζ w‖ * ‖I‖ ^ r
        ≤ (g₀ ^ (r + 1) * (r.factorial : ℝ)) * (4 / binAnchor p) ^ r :=
          mul_le_mul h1 h2 (pow_nonneg (norm_nonneg _) _)
            (mul_nonneg (pow_nonneg hg₀pos.le _) (Nat.cast_nonneg _))
      _ = g₀ * (g₀ ^ r * (r.factorial : ℝ) / (binAnchor p / 4) ^ r) := by
          rw [h3]; ring
  refine le_trans (fringeInner_split_norm U I q⁻¹
    (fun r => X.fringe word sign n' π r (binAnchor p) q ζ w)
    (fun r j => chargeSeries (fun κ => X.formal word sign n' π r j κ w) ζ) N
    (binOrderOuter X G word sign n' p) (binOrderInner X word sign n' p') hN Mu hMu0 (hMu _ hmid)
    hI1 Kf (fun r => g₀ * (g₀ ^ r * (r.factorial : ℝ) / (binAnchor p / 4) ^ r))
    (Real.exp (-(c * ‖q‖))) (C2 * (binAnchor p)⁻¹ ^ N) hFS hFI hTB) ?_
  rw [Real.rpow_zero, mul_one, hCtot]
  have hS0 : 0 ≤ ∑ r ∈ Finset.range N, Kf r := Finset.sum_nonneg fun r _ => hKf_nonneg r
  have hE0 : 0 ≤ Real.exp (-(c * ‖q‖)) := (Real.exp_pos _).le
  have hb0 : 0 ≤ (binAnchor p)⁻¹ ^ N := pow_nonneg (inv_nonneg.mpr (binAnchor_pos p).le) N
  have hpos : 0 ≤ Mu * ((∑ r ∈ Finset.range N, Kf r) * (binAnchor p)⁻¹ ^ N +
      C2 * Real.exp (-(c * ‖q‖))) :=
    mul_nonneg hMu0 (add_nonneg (mul_nonneg hS0 hb0) (mul_nonneg hC2nn hE0))
  have heq : Mu * ((∑ r ∈ Finset.range N, Kf r) + C2) *
      (Real.exp (-(c * ‖q‖)) + (binAnchor p)⁻¹ ^ N) =
      Mu * ((∑ r ∈ Finset.range N, Kf r) * Real.exp (-(c * ‖q‖)) + C2 * (binAnchor p)⁻¹ ^ N) +
        Mu * ((∑ r ∈ Finset.range N, Kf r) * (binAnchor p)⁻¹ ^ N +
          C2 * Real.exp (-(c * ‖q‖))) := by
    ring
  linarith

end Hilbert16.AdditiveA
