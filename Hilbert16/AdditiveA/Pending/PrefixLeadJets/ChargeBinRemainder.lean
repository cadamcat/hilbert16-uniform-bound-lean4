import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeArgumentsRatio
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.GevreyTail
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.PrefactorBound
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # The finite charge expansion with the bin orders of the charges -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The proportion `propOuter` is at most `1 / (8 max 1 G)`, where `G` is the Gevrey constant of
any fringe coefficient of a prefactor of the charge. -/
private lemma propOuter_le_gevrey_inv (X : AdditiveChargeData K model)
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

/-- The Gevrey constant `G` of a prefactor satisfies `G * propOuter ≤ 1 / 8`. -/
private lemma gevrey_mul_propOuter_le (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (hπ : π ∈ X.prefactors word sign n') :
    (X.fringe_gevrey word sign n' π).choose * propOuter X G word sign n' ≤ 1 / 8 := by
  have hpos := (X.fringe_gevrey word sign n' π).choose_spec.1
  have hle := propOuter_le_gevrey_inv X G word sign n' π hπ
  have hM : 0 < max 1 (X.fringe_gevrey word sign n' π).choose :=
    lt_of_lt_of_le one_pos (le_max_left _ _)
  calc (X.fringe_gevrey word sign n' π).choose * propOuter X G word sign n'
      ≤ (X.fringe_gevrey word sign n' π).choose *
          (1 / (8 * max 1 (X.fringe_gevrey word sign n' π).choose)) :=
        mul_le_mul_of_nonneg_left hle hpos.le
    _ ≤ 1 / 8 := by
        rw [mul_one_div, div_le_iff₀ (mul_pos (by norm_num) hM)]
        linarith [le_max_right 1 (X.fringe_gevrey word sign n' π).choose]

/-- A segment `J₁ ≤ j < J₂` of the fringe coefficients of one prefactor, at the inverse outer
clock, is at most `2 G (1/2)^{J₁}` for the Gevrey constant `G` of that prefactor. -/
private lemma norm_fringe_Ico_le (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (hπ : π ∈ X.prefactors word sign n') (p : ℤ) (q Q : ℂ)
    (w : ComplexSpace a) (J₁ : ℕ)
    (hq : (q, Q) ∈ additiveAClockRoom X.threshold X.slope X.angle sign) (hw : w ∈ X.room)
    (hQ : 0 < ‖Q‖) (hR₁ : (1 / 2) * ‖Q‖ ≤ binAnchor p) (hR₂ : binAnchor p ≤ 2 * ‖Q‖) :
    ‖∑ j ∈ Finset.Ico J₁ (binOrderOuter X G word sign n' p),
        X.fringe word sign n' π j (binAnchor p) q (chargeArguments X.denominator q Q) w * Q⁻¹ ^ j‖ ≤
      2 * (X.fringe_gevrey word sign n' π).choose * (1 / 2) ^ J₁ := by
  have hspec := (X.fringe_gevrey word sign n' π).choose_spec
  have hG₀pos : 0 < (X.fringe_gevrey word sign n' π).choose := hspec.1
  have hq' : q ∈ additiveInnerRoom X.threshold X.angle sign := ⟨hq.1, hq.2.2.2.1⟩
  have h4q : 4 * ‖q‖ < ‖Q‖ := hq.2.1
  have hqR : ‖q‖ < binAnchor p := by linarith
  have hζ : chargeArguments X.denominator q Q ∈ Metric.ball 0 X.radius :=
    Metric.ball_subset_ball (by linarith [X.radius_positive]) (X.arguments_mem sign q Q hq)
  have hc : ∀ j : ℕ, ‖X.fringe word sign n' π j (binAnchor p) q
      (chargeArguments X.denominator q Q) w‖ ≤
      (X.fringe_gevrey word sign n' π).choose ^ (j + 1) * (j.factorial : ℝ) :=
    fun j => hspec.2 j (binAnchor p) q _ w hq' hqR hζ hw
      (norm_chargeArguments_zero_pow_mul_lt X.denominator_pos
        (fun h => by have h1 := hq'.1; rw [h, Complex.zero_re] at h1; linarith [X.threshold_large])
        (norm_pos_iff.mp hQ) (by linarith))
  have hP0 : 0 ≤ propOuter X G word sign n' := (propOuter_pos X G word sign n').le
  have hA0 : 0 ≤ (3 / 4) * propOuter X G word sign n' * binAnchor p :=
    mul_nonneg (mul_nonneg (by norm_num) hP0) (binAnchor_pos p).le
  have hJfl : (binOrderOuter X G word sign n' p : ℝ) ≤
      (3 / 4) * propOuter X G word sign n' * binAnchor p := by
    unfold binOrderOuter
    exact Nat.floor_le hA0
  have hJ2 : (binOrderOuter X G word sign n' p : ℝ) ≤
      (3 / 4) * propOuter X G word sign n' * (2 * ‖Q‖) :=
    hJfl.trans (mul_le_mul_of_nonneg_left hR₂ (mul_nonneg (by norm_num) hP0))
  have hGP := gevrey_mul_propOuter_le X G word sign n' π hπ
  have hsmall : (X.fringe_gevrey word sign n' π).choose *
      (binOrderOuter X G word sign n' p : ℝ) * ‖Q⁻¹‖ ≤ 1 / 2 := by
    rw [norm_inv, mul_inv_le_iff₀ hQ]
    calc (X.fringe_gevrey word sign n' π).choose * (binOrderOuter X G word sign n' p : ℝ)
        ≤ (X.fringe_gevrey word sign n' π).choose *
            ((3 / 4) * propOuter X G word sign n' * (2 * ‖Q‖)) :=
          mul_le_mul_of_nonneg_left hJ2 hG₀pos.le
      _ = (3 / 2) * (((X.fringe_gevrey word sign n' π).choose * propOuter X G word sign n') *
            ‖Q‖) := by ring
      _ ≤ (3 / 2) * ((1 / 8) * ‖Q‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGP hQ.le) (by norm_num)
      _ ≤ 1 / 2 * ‖Q‖ := by linarith
  exact norm_sum_Ico_gevrey_le hG₀pos.le
    (fun j => X.fringe word sign n' π j (binAnchor p) q (chargeArguments X.denominator q Q) w)
    hc Q⁻¹ hsmall

/-- Removing the terms `J₁ ≤ j < J₂` from the fringe term of a charge, as a difference of two
truncations at the orders `J₁` and `J₂`. -/
private lemma chargeFringeTerm_sub_eq_neg (d : ℕ) (P : Finset (ℤ × ℤ × ℕ × ℕ))
    (fr : ℤ × ℤ × ℕ × ℕ → ℕ → ℝ → ℂ → (Fin 5 → ℂ) → ComplexSpace a → ℂ)
    {J₁ J₂ : ℕ} (hJ : J₁ ≤ J₂) (R : ℝ) (q Q : ℂ) (w : ComplexSpace a) :
    chargeFringeTerm d P fr J₁ R q Q w - chargeFringeTerm d P fr J₂ R q Q w =
      -∑ π ∈ P, chargePrefactor d π q Q *
        ∑ j ∈ Finset.Ico J₁ J₂, fr π j R q (chargeArguments d q Q) w * Q⁻¹ ^ j := by
  unfold chargeFringeTerm
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [← Finset.sum_range_add_sum_Ico _ hJ]
  ring

/-- For `β > 0` and a natural power `N`, the product `(1 + x)^N e^{-β x}` is at most a constant
times `e^{-β x / 2}` on `x ≥ 0`. -/
private lemma poly_mul_exp_le (N : ℕ) {β : ℝ} (hβ : 0 < β) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, 0 ≤ x →
      (1 + x) ^ N * Real.exp (-(β * x)) ≤ A * Real.exp (-(β / 2 * x)) := by
  have hβne : β ≠ 0 := hβ.ne'
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hN1ne : (N : ℝ) + 1 ≠ 0 := hN1.ne'
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1 + 2 * ((N : ℝ) + 1) / β := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by
    have : 0 ≤ 2 * ((N : ℝ) + 1) / β := div_nonneg (by positivity) hβ.le
    rw [hM]
    linarith
  have hM0 : 0 ≤ M := by linarith
  refine ⟨M ^ (N + 1), pow_nonneg hM0 _, fun x hx => ?_⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = β * x / (2 * ((N : ℝ) + 1)) := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by
    rw [hy]
    exact div_nonneg (mul_nonneg hβ.le hx) (by positivity)
  have hkey : M * y = x + β * x / (2 * ((N : ℝ) + 1)) := by
    rw [hM, hy]
    field_simp
    ring
  have hxM : 1 + x ≤ M * (1 + y) := by
    have h1 : M * (1 + y) = M + M * y := by ring
    have h2 : 0 ≤ β * x / (2 * ((N : ℝ) + 1)) := div_nonneg (mul_nonneg hβ.le hx) (by positivity)
    linarith
  have hexp : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have hxE : 1 + x ≤ M * Real.exp y := hxM.trans (mul_le_mul_of_nonneg_left hexp hM0)
  have hpow : (1 + x) ^ N ≤ (M * Real.exp y) ^ (N + 1) :=
    (pow_le_pow_right₀ (by linarith) (by omega : N ≤ N + 1)).trans
      (pow_le_pow_left₀ (by linarith) hxE (N + 1))
  have hexpN : Real.exp y ^ (N + 1) = Real.exp (β / 2 * x) := by
    rw [← Real.exp_nat_mul]
    congr 1
    rw [hy]
    push_cast
    field_simp
  calc (1 + x) ^ N * Real.exp (-(β * x))
      ≤ (M * Real.exp y) ^ (N + 1) * Real.exp (-(β * x)) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = M ^ (N + 1) * Real.exp (β / 2 * x) * Real.exp (-(β * x)) := by
        rw [mul_pow, hexpN]
    _ = M ^ (N + 1) * Real.exp (-(β / 2 * x)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-- On the clock room, at an outer anchor `binAnchor p` within a factor `2` of `|Q|`, the jet
minus the charges `n' ∈ N` of the finite expansion, each truncated at its own bin order
`binOrderOuter … n' p`, is at most `C ((1 + |Q|)^C |e^{-(Q-q)}|^{Kc+1} + e^{-c|Q|})`, when `N` lies in
`0, …, Kc` and contains every charge `≤ Kc` with prefactors.

Proof sketch: `X.fringe_remainder word sign Kc` gives `p₀ := (X.fringe_remainder word sign Kc).choose`
(this is the `pRem` of `propOuter … Kc`, `PrefixShifts.lean:2398`, so `propOuter … Kc ≤ p₀`). Put
`p' := (1/4) · min_{n' ≤ Kc} propOuter X G word sign n'` (`Finset.inf'` over `range (Kc + 1)`, positive by
`propOuter_pos`), so `p' ≤ p₀`; take `T, decay, constant` of `fringe_remainder` at `p'`, and
`J' := ⌊p' ‖Q‖⌋₊`: then `J' ≤ p' ‖Q‖` and `p' ‖Q‖ ≤ 2 J'` once `p' ‖Q‖ ≥ 2` (`Nat.floor_le`,
`Nat.lt_floor_add_one`); `R := binAnchor p` satisfies `‖Q‖ ≤ 4 R`, `R ≤ 4 ‖Q‖`.
Write the left side as `(jet − chargeFringeSum … Kc J' R q Q w) + Σ_{n' ≤ Kc} e^{-n'(Q-q)} D_{n'}`
with `D_{n'} = chargeFringeTerm (n', J') − [n' ∈ N] chargeFringeTerm (n', J_{n'})`; for `n' ∉ N` the
prefactors are empty (contrapositive of the last hypothesis), so both terms vanish. For `n' ∈ N`,
`J' ≤ J_{n'} := binOrderOuter … n' p = ⌊(3/4) propOuter n' R⌋₊` once `‖Q‖` is large
(`R ≥ ‖Q‖/2`, `(3/8) propOuter n' ‖Q‖ − 1 ≥ (1/4) propOuter n' ‖Q‖`), so
`D_{n'} = −Σ_π prefactor_π Σ_{j ∈ Ico J' J_{n'}} fringe … j R q ζ w Q⁻¹^j` with `ζ = chargeArguments`
(`X.arguments_mem`). With `G_π := (X.fringe_gevrey word sign n' π).choose`,
`G_π J_{n'} ‖Q⁻¹‖ ≤ G_π (3/4) propOuter n' · 2 ≤ 3/16` (`propOuter ≤ 1/(8 max 1 G_π)` as in
`norm_frozenOuterFringeSum_le`, `PrefixColumnStructure/FrozenOuterFringeBound.lean`); the fringe
hypotheses hold (`q ∈ additiveInnerRoom` and `‖q‖ < ‖Q‖/4 < R` from the clock room). So
`norm_sum_Ico_gevrey_le` (`GevreyTail.lean`) gives `≤ 2 G_π 2^{-J'}`, and `norm_chargePrefactor_le`
(`PrefactorBound.lean`; `1 ≤ ‖q‖` from `threshold > 1`) bounds the prefactor by `C_π (1 + ‖Q‖)^{N_π}`.
`|e^{-n'(Q-q)}| ≤ 1` (`(Q - q).re > slope · log ‖Q‖ ≥ 0`). Finally
`(1 + ‖Q‖)^N 2^{-J'} ≤ C' e^{-c‖Q‖}` with `c := p' log 2 / 4` (`J' ≥ p'‖Q‖/2`), and the constants are
maxima over the finitely many `(n', π)`, `n' ≤ Kc`. Source: `06-additive.tex:1173–1183,945–976`. -/
theorem additive_outerBins_charge_remainder (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool) (Kc : ℕ) :
    ∃ T₀ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (q Q : ℂ) (w : ComplexSpace a) (p : ℤ) (N : Finset ℕ),
        (q, Q) ∈ additiveAClockRoom X.threshold X.slope X.angle sign → T₀ < ‖Q‖ → w ∈ X.room →
        (1 / 2) * ‖Q‖ ≤ binAnchor p → binAnchor p ≤ 2 * ‖Q‖ →
        N ⊆ Finset.range (Kc + 1) →
        (∀ n' ≤ Kc, (X.prefactors word sign n').Nonempty → n' ∈ N) →
        ‖X.jet word q Q w - ∑ n' ∈ N, Complex.exp (-(n' : ℂ) * (Q - q)) *
            chargeFringeTerm X.denominator (X.prefactors word sign n') (X.fringe word sign n')
              (binOrderOuter X G word sign n' p) (binAnchor p) q Q w‖ ≤
          C * ((1 + ‖Q‖) ^ C * ‖Complex.exp (-(Q - q))‖ ^ (Kc + 1) + Real.exp (-(c * ‖Q‖))) := by
  -- the positive minimum of the outer proportions over the charges `n' ≤ Kc`
  have hne : (Finset.range (Kc + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos Kc)⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (Finset.range (Kc + 1)).inf' hne
      (fun n => propOuter X G word sign n) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by
    rw [hδ]
    exact (Finset.lt_inf'_iff hne).mpr fun n _ => propOuter_pos X G word sign n
  have hδle : ∀ n ∈ Finset.range (Kc + 1), δ ≤ propOuter X G word sign n := by
    intro n hn
    rw [hδ]
    exact Finset.inf'_le _ hn
  obtain ⟨p', hp'⟩ : ∃ p' : ℝ, p' = δ / 4 := ⟨_, rfl⟩
  have hp'pos : 0 < p' := by
    rw [hp']
    exact div_pos hδpos (by norm_num)
  have hKc : Kc ∈ Finset.range (Kc + 1) := Finset.mem_range.mpr (Nat.lt_succ_self Kc)
  have hpRem : propOuter X G word sign Kc ≤ (X.fringe_remainder word sign Kc).choose := by
    unfold propOuter
    dsimp only
    exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hp'le : p' ≤ (X.fringe_remainder word sign Kc).choose := by
    have := hδle Kc hKc
    linarith
  obtain ⟨T, decay, constant, hdec, hconst, hrem⟩ :=
    (X.fringe_remainder word sign Kc).choose_spec.2 p' hp'pos hp'le
  -- polynomial bounds of the prefactors
  have hPre : ∀ π : ℤ × ℤ × ℕ × ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ q Q : ℂ, 1 ≤ ‖q‖ → ‖q‖ ≤ ‖Q‖ →
      ‖chargePrefactor X.denominator π q Q‖ ≤ C * (1 + ‖Q‖) ^ N :=
    fun π => norm_chargePrefactor_le X.denominator X.denominator_pos π
  choose Cp hCp Np hNp using hPre
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = Real.log 2 * p' / 2 := ⟨_, rfl⟩
  have hβpos : 0 < β := by
    rw [hβ]
    exact div_pos (mul_pos hlog2 hp'pos) (by norm_num)
  obtain ⟨Ntot, hNtot⟩ : ∃ N : ℕ, N = ∑ n ∈ Finset.range (Kc + 1),
      ∑ π ∈ X.prefactors word sign n, Np π := ⟨_, rfl⟩
  obtain ⟨KS, hKS⟩ : ∃ K' : ℝ, K' = ∑ n ∈ Finset.range (Kc + 1),
      ∑ π ∈ X.prefactors word sign n, Cp π * (2 * (X.fringe_gevrey word sign n π).choose) :=
    ⟨_, rfl⟩
  have hKS0 : 0 ≤ KS := by
    rw [hKS]
    refine Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun π _ => ?_
    exact mul_nonneg (hCp π) (by linarith [(X.fringe_gevrey word sign n π).choose_spec.1])
  obtain ⟨A, hA0, hA⟩ := poly_mul_exp_le Ntot hβpos
  obtain ⟨cc, hcc⟩ : ∃ c : ℝ, c = min decay (β / 2) := ⟨_, rfl⟩
  have hcc0 : 0 < cc := by
    rw [hcc]
    exact lt_min hdec (by linarith)
  have hccd : cc ≤ decay := by
    rw [hcc]
    exact min_le_left _ _
  have hccb : cc ≤ β / 2 := by
    rw [hcc]
    exact min_le_right _ _
  obtain ⟨Kf, hKf⟩ : ∃ K' : ℝ, K' = constant + KS * A := ⟨_, rfl⟩
  have hKf0 : 0 ≤ Kf := by
    rw [hKf]
    have := mul_nonneg hKS0 hA0
    linarith
  have hNt : (0 : ℝ) ≤ Ntot := Nat.cast_nonneg _
  obtain ⟨Cf, hCf⟩ : ∃ C' : ℝ, C' = Kf + constant + (Ntot : ℝ) := ⟨_, rfl⟩
  have hCf0 : 0 < Cf := by
    rw [hCf]
    linarith
  have hconstCf : constant ≤ Cf := by
    rw [hCf]
    linarith
  have hKfCf : Kf ≤ Cf := by
    rw [hCf]
    linarith
  refine ⟨max (max T 1) (2 / p'), Cf, cc, hCf0, hcc0, ?_⟩
  intro q Q w p N hq hT₀Q hw hR₁ hR₂ hNsub hNmem
  -- the regime of the clocks
  have hT1 : T < ‖Q‖ := lt_of_le_of_lt ((le_max_left T 1).trans (le_max_left _ _)) hT₀Q
  have h1x : 1 < ‖Q‖ := lt_of_le_of_lt ((le_max_right T 1).trans (le_max_left _ _)) hT₀Q
  have h2x : 2 / p' < ‖Q‖ := lt_of_le_of_lt (le_max_right _ _) hT₀Q
  have hx0 : 0 < ‖Q‖ := by linarith
  have hpx2 : 2 < p' * ‖Q‖ := by
    rw [mul_comm]
    exact (div_lt_iff₀ hp'pos).mp h2x
  have hq4 : 4 * ‖q‖ < ‖Q‖ := hq.2.1
  have hqQ : ‖q‖ ≤ ‖Q‖ := by linarith [norm_nonneg q]
  have hthr : X.threshold < q.re := hq.1
  have hq1 : 1 ≤ ‖q‖ := by linarith [Complex.re_le_norm q, X.threshold_large]
  have hslope : X.slope * Real.log ‖Q‖ < (Q - q).re := hq.2.2.1
  have hre : 0 ≤ (Q - q).re := by
    have hlog : 0 ≤ Real.log ‖Q‖ := Real.log_nonneg h1x.le
    have hsl : 0 ≤ X.slope * Real.log ‖Q‖ := mul_nonneg (by linarith [X.slope_large]) hlog
    linarith
  -- the order `J` of the outer fringe sum
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, J = ⌊p' * ‖Q‖⌋₊ := ⟨_, rfl⟩
  have hJup : p' * ‖Q‖ < (J : ℝ) + 1 := by
    rw [hJ]
    exact Nat.lt_floor_add_one _
  have hJdown : (J : ℝ) ≤ p' * ‖Q‖ := by
    rw [hJ]
    exact Nat.floor_le (mul_pos hp'pos hx0).le
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have hJ2 : p' * ‖Q‖ ≤ 2 * (J : ℝ) := by linarith
  have hJhalf : p' * ‖Q‖ / 2 ≤ (J : ℝ) := by linarith
  have hR' : ‖Q‖ / 2 ≤ binAnchor p := by linarith
  -- the main term: the jet minus the truncated fringe sum at the order `J`
  have hmain := hrem q Q hq hT1 w hw (binAnchor p) (by linarith) (by linarith) J hJ2 hJdown
  unfold chargeFringeSum at hmain
  have hNle : ∀ n ∈ Finset.range (Kc + 1), ∀ π ∈ X.prefactors word sign n, Np π ≤ Ntot := by
    intro n hn π hπ
    rw [hNtot]
    exact (Finset.single_le_sum (f := Np) (fun _ _ => Nat.zero_le _) hπ).trans
      (Finset.single_le_sum (f := fun n => ∑ π ∈ X.prefactors word sign n, Np π)
        (fun _ _ => Nat.zero_le _) hn)
  -- the difference of the truncations, charge by charge
  have hper : ∀ n ∈ Finset.range (Kc + 1),
      ‖chargeFringeTerm X.denominator (X.prefactors word sign n) (X.fringe word sign n) J
          (binAnchor p) q Q w -
        (if n ∈ N then chargeFringeTerm X.denominator (X.prefactors word sign n)
          (X.fringe word sign n) (binOrderOuter X G word sign n p) (binAnchor p) q Q w
          else 0)‖ ≤
      ∑ π ∈ X.prefactors word sign n, Cp π * ((1 + ‖Q‖) ^ Ntot *
        (2 * (X.fringe_gevrey word sign n π).choose * (1 / 2) ^ J)) := by
    intro n hn
    have hnK : n ≤ Kc := by
      have := Finset.mem_range.mp hn
      omega
    by_cases hN : n ∈ N
    · simp only [hN, ↓reduceIte]
      have hJle : J ≤ binOrderOuter X G word sign n p := by
        rw [hJ]
        unfold binOrderOuter
        apply Nat.floor_le_floor
        have hpn : p' ≤ propOuter X G word sign n / 4 := by
          have := hδle n hn
          linarith
        have hP0 := (propOuter_pos X G word sign n).le
        calc p' * ‖Q‖ ≤ propOuter X G word sign n / 4 * ‖Q‖ :=
              mul_le_mul_of_nonneg_right hpn hx0.le
          _ ≤ (3 / 4) * propOuter X G word sign n * (‖Q‖ / 2) := by
              linarith only [mul_nonneg hP0 hx0.le]
          _ ≤ (3 / 4) * propOuter X G word sign n * binAnchor p :=
              mul_le_mul_of_nonneg_left hR' (mul_nonneg (by norm_num) hP0)
      rw [chargeFringeTerm_sub_eq_neg X.denominator (X.prefactors word sign n)
        (X.fringe word sign n) hJle, norm_neg]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun π hπ => ?_)
      rw [norm_mul]
      have hpref := hNp π q Q hq1 hqQ
      have hsum := norm_fringe_Ico_le X G word sign n π hπ p q Q w J hq hw hx0 hR₁ hR₂
      have hpow : (1 + ‖Q‖) ^ Np π ≤ (1 + ‖Q‖) ^ Ntot :=
        pow_le_pow_right₀ (by linarith) (hNle n hn π hπ)
      have hG0 : 0 ≤ (X.fringe_gevrey word sign n π).choose :=
        (X.fringe_gevrey word sign n π).choose_spec.1.le
      have hnn : 0 ≤ 2 * (X.fringe_gevrey word sign n π).choose * (1 / 2) ^ J :=
        mul_nonneg (mul_nonneg (by norm_num) hG0) (by positivity)
      calc ‖chargePrefactor X.denominator π q Q‖ * ‖∑ j ∈ Finset.Ico J
              (binOrderOuter X G word sign n p), X.fringe word sign n π j (binAnchor p) q
                (chargeArguments X.denominator q Q) w * Q⁻¹ ^ j‖
          ≤ (Cp π * (1 + ‖Q‖) ^ Np π) * (2 * (X.fringe_gevrey word sign n π).choose *
              (1 / 2) ^ J) :=
            mul_le_mul hpref hsum (norm_nonneg _)
              (mul_nonneg (hCp π) (pow_nonneg (by linarith) _))
        _ = Cp π * ((1 + ‖Q‖) ^ Np π * (2 * (X.fringe_gevrey word sign n π).choose *
              (1 / 2) ^ J)) := by ring
        _ ≤ Cp π * ((1 + ‖Q‖) ^ Ntot * (2 * (X.fringe_gevrey word sign n π).choose *
              (1 / 2) ^ J)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hnn) (hCp π)
    · simp only [hN, ↓reduceIte]
      have hP : X.prefactors word sign n = ∅ := by
        rw [← Finset.not_nonempty_iff_eq_empty]
        intro hne'
        exact hN (hNmem n hnK hne')
      rw [hP]
      simp [chargeFringeTerm]
  -- the exponential factors have modulus at most one
  have he : ∀ n : ℕ, ‖Complex.exp (-(n : ℂ) * (Q - q))‖ ≤ 1 := by
    intro n
    rw [Complex.norm_exp]
    apply Real.exp_le_one_iff.mpr
    have hre_n : (-(n : ℂ) * (Q - q)).re = -((n : ℝ) * (Q - q).re) := by
      simp [Complex.mul_re]
    rw [hre_n]
    exact neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg n) hre)
  -- the bin difference is bounded
  have hD : ‖∑ n ∈ Finset.range (Kc + 1), Complex.exp (-(n : ℂ) * (Q - q)) *
      (chargeFringeTerm X.denominator (X.prefactors word sign n) (X.fringe word sign n) J
          (binAnchor p) q Q w -
        (if n ∈ N then chargeFringeTerm X.denominator (X.prefactors word sign n)
          (X.fringe word sign n) (binOrderOuter X G word sign n p) (binAnchor p) q Q w
          else 0))‖ ≤
      KS * ((1 + ‖Q‖) ^ Ntot * (1 / 2) ^ J) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ Finset.range (Kc + 1), ‖Complex.exp (-(n : ℂ) * (Q - q)) *
            (chargeFringeTerm X.denominator (X.prefactors word sign n) (X.fringe word sign n) J
              (binAnchor p) q Q w -
              (if n ∈ N then chargeFringeTerm X.denominator (X.prefactors word sign n)
                (X.fringe word sign n) (binOrderOuter X G word sign n p) (binAnchor p) q Q w
                else 0))‖
        ≤ ∑ n ∈ Finset.range (Kc + 1), ∑ π ∈ X.prefactors word sign n,
            Cp π * ((1 + ‖Q‖) ^ Ntot * (2 * (X.fringe_gevrey word sign n π).choose *
              (1 / 2) ^ J)) :=
          Finset.sum_le_sum fun n hn => by
            rw [norm_mul]
            exact (mul_le_of_le_one_left (norm_nonneg _) (he n)).trans (hper n hn)
      _ = KS * ((1 + ‖Q‖) ^ Ntot * (1 / 2) ^ J) := by
          rw [hKS, Finset.sum_mul]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun π _ => ?_
          ring
  -- the sum over `N` equals the indicator sum over the range
  have hS : ∑ n ∈ Finset.range (Kc + 1), Complex.exp (-(n : ℂ) * (Q - q)) *
      (if n ∈ N then chargeFringeTerm X.denominator (X.prefactors word sign n)
        (X.fringe word sign n) (binOrderOuter X G word sign n p) (binAnchor p) q Q w else 0) =
      ∑ n ∈ N, Complex.exp (-(n : ℂ) * (Q - q)) *
        chargeFringeTerm X.denominator (X.prefactors word sign n) (X.fringe word sign n)
          (binOrderOuter X G word sign n p) (binAnchor p) q Q w := by
    have h1 := Finset.sum_subset hNsub
      (f := fun n : ℕ => Complex.exp (-(n : ℂ) * (Q - q)) *
        (if n ∈ N then chargeFringeTerm X.denominator (X.prefactors word sign n)
          (X.fringe word sign n) (binOrderOuter X G word sign n p) (binAnchor p) q Q w else 0))
      (fun n _ hn => by simp [hn])
    have h2 : ∑ n ∈ N, Complex.exp (-(n : ℂ) * (Q - q)) *
        (if n ∈ N then chargeFringeTerm X.denominator (X.prefactors word sign n)
          (X.fringe word sign n) (binOrderOuter X G word sign n p) (binAnchor p) q Q w else 0) =
        ∑ n ∈ N, Complex.exp (-(n : ℂ) * (Q - q)) *
          chargeFringeTerm X.denominator (X.prefactors word sign n) (X.fringe word sign n)
            (binOrderOuter X G word sign n p) (binAnchor p) q Q w :=
      Finset.sum_congr rfl fun n hn => by simp [hn]
    exact h1.symm.trans h2
  -- the left side splits into the main term and the bin difference
  have hD_eq : ∑ n ∈ Finset.range (Kc + 1), Complex.exp (-(n : ℂ) * (Q - q)) *
      (chargeFringeTerm X.denominator (X.prefactors word sign n) (X.fringe word sign n) J
          (binAnchor p) q Q w -
        (if n ∈ N then chargeFringeTerm X.denominator (X.prefactors word sign n)
          (X.fringe word sign n) (binOrderOuter X G word sign n p) (binAnchor p) q Q w
          else 0)) =
      ∑ n ∈ Finset.range (Kc + 1), Complex.exp (-(n : ℂ) * (Q - q)) *
        chargeFringeTerm X.denominator (X.prefactors word sign n) (X.fringe word sign n) J
          (binAnchor p) q Q w -
      ∑ n ∈ N, Complex.exp (-(n : ℂ) * (Q - q)) *
        chargeFringeTerm X.denominator (X.prefactors word sign n) (X.fringe word sign n)
          (binOrderOuter X G word sign n p) (binAnchor p) q Q w := by
    rw [← hS, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  have hL : X.jet word q Q w - ∑ n ∈ N, Complex.exp (-(n : ℂ) * (Q - q)) *
        chargeFringeTerm X.denominator (X.prefactors word sign n) (X.fringe word sign n)
          (binOrderOuter X G word sign n p) (binAnchor p) q Q w =
      (X.jet word q Q w - ∑ n ∈ Finset.range (Kc + 1), Complex.exp (-(n : ℂ) * (Q - q)) *
        chargeFringeTerm X.denominator (X.prefactors word sign n) (X.fringe word sign n) J
          (binAnchor p) q Q w) +
      ∑ n ∈ Finset.range (Kc + 1), Complex.exp (-(n : ℂ) * (Q - q)) *
        (chargeFringeTerm X.denominator (X.prefactors word sign n) (X.fringe word sign n) J
          (binAnchor p) q Q w -
        (if n ∈ N then chargeFringeTerm X.denominator (X.prefactors word sign n)
          (X.fringe word sign n) (binOrderOuter X G word sign n p) (binAnchor p) q Q w
          else 0)) := by
    rw [hD_eq]
    ring
  rw [hL]
  refine (norm_add_le _ _).trans ?_
  have hE0 : 0 ≤ ‖Complex.exp (-(Q - q))‖ ^ (Kc + 1) := by positivity
  have hZ1 : (1 + ‖Q‖) ^ constant ≤ (1 + ‖Q‖) ^ Cf :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hconstCf
  have hdecay : Real.exp (-(decay * ‖Q‖)) ≤ Real.exp (-(cc * ‖Q‖)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hccd hx0.le))
  have hMainB : constant * ((1 + ‖Q‖) ^ constant * ‖Complex.exp (-(Q - q))‖ ^ (Kc + 1) +
      Real.exp (-(decay * ‖Q‖))) ≤
      constant * ((1 + ‖Q‖) ^ Cf * ‖Complex.exp (-(Q - q))‖ ^ (Kc + 1) +
        Real.exp (-(cc * ‖Q‖))) :=
    mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hZ1 hE0) hdecay) hconst.le
  have hZ0 : 0 ≤ (1 + ‖Q‖) ^ Cf * ‖Complex.exp (-(Q - q))‖ ^ (Kc + 1) +
      Real.exp (-(cc * ‖Q‖)) := by positivity
  have hexpZ : Real.exp (-(cc * ‖Q‖)) ≤ (1 + ‖Q‖) ^ Cf * ‖Complex.exp (-(Q - q))‖ ^ (Kc + 1) +
      Real.exp (-(cc * ‖Q‖)) :=
    le_add_of_nonneg_left (mul_nonneg (by positivity) hE0)
  have hpoly : (1 + ‖Q‖) ^ Ntot * (1 / 2) ^ J ≤ A * Real.exp (-(cc * ‖Q‖)) := by
    have h12 : (1 / 2 : ℝ) ^ J ≤ Real.exp (-(β * ‖Q‖)) := by
      have e1 : (1 / 2 : ℝ) ^ J = Real.exp ((J : ℝ) * Real.log (1 / 2)) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
      rw [e1]
      apply Real.exp_le_exp.mpr
      have hlog : Real.log (1 / 2) = -Real.log 2 := by
        rw [one_div, Real.log_inv]
      have hβx : β * ‖Q‖ = Real.log 2 * (p' * ‖Q‖ / 2) := by
        rw [hβ]
        ring
      rw [hlog]
      linarith only [mul_le_mul_of_nonneg_left hJhalf hlog2.le, hβx]
    calc (1 + ‖Q‖) ^ Ntot * (1 / 2) ^ J ≤ (1 + ‖Q‖) ^ Ntot * Real.exp (-(β * ‖Q‖)) :=
          mul_le_mul_of_nonneg_left h12 (pow_nonneg (by linarith) _)
      _ ≤ A * Real.exp (-(β / 2 * ‖Q‖)) := hA ‖Q‖ hx0.le
      _ ≤ A * Real.exp (-(cc * ‖Q‖)) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hccb hx0.le))) hA0
  have hDA1 : KS * ((1 + ‖Q‖) ^ Ntot * (1 / 2) ^ J) ≤ KS * (A * Real.exp (-(cc * ‖Q‖))) :=
    mul_le_mul_of_nonneg_left hpoly hKS0
  have hDA2 : KS * (A * Real.exp (-(cc * ‖Q‖))) ≤
      KS * (A * ((1 + ‖Q‖) ^ Cf * ‖Complex.exp (-(Q - q))‖ ^ (Kc + 1) +
        Real.exp (-(cc * ‖Q‖)))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexpZ hA0) hKS0
  have hKfZ : Kf * ((1 + ‖Q‖) ^ Cf * ‖Complex.exp (-(Q - q))‖ ^ (Kc + 1) +
      Real.exp (-(cc * ‖Q‖))) =
      constant * ((1 + ‖Q‖) ^ Cf * ‖Complex.exp (-(Q - q))‖ ^ (Kc + 1) +
        Real.exp (-(cc * ‖Q‖))) + KS * (A * ((1 + ‖Q‖) ^ Cf * ‖Complex.exp (-(Q - q))‖ ^ (Kc + 1) +
        Real.exp (-(cc * ‖Q‖)))) := by
    rw [hKf]
    ring
  have hKfZ' : Kf * ((1 + ‖Q‖) ^ Cf * ‖Complex.exp (-(Q - q))‖ ^ (Kc + 1) +
      Real.exp (-(cc * ‖Q‖))) ≤
      Cf * ((1 + ‖Q‖) ^ Cf * ‖Complex.exp (-(Q - q))‖ ^ (Kc + 1) +
        Real.exp (-(cc * ‖Q‖))) :=
    mul_le_mul_of_nonneg_right hKfCf hZ0
  linarith [hmain, hMainB, hD, hDA1, hDA2, hKfZ, hKfZ']

end Hilbert16.AdditiveA
