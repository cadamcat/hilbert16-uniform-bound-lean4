import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.ChargeSeriesNorm
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.FrozenInnerFormalBound
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.OptimalGevreySum
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # Neighbouring frozen formal sums in the inner order -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

/-- A finite minimum folded from the top element `1` over a finset of positive reals is positive. -/
private lemma frozenInner_fold_min_pos :
    ∀ s : Finset ℝ, (∀ r ∈ s, 0 < r) → 0 < s.fold min 1 id := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; norm_num
  | insert a s _ ih =>
      intro hs
      rw [Finset.fold_insert_idem]
      exact lt_min (hs a (Finset.mem_insert_self a s))
        (ih fun r hr => hs r (Finset.mem_insert_of_mem hr))

/-- The difference of the sums over `range N₁` and `range N₂` is minus the sum over `Ico N₁ N₂`. -/
private lemma frozenInner_sum_range_sub_eq_neg_Ico (f : ℕ → ℂ) {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    ∑ s ∈ Finset.range N₁, f s - ∑ s ∈ Finset.range N₂, f s =
      -∑ s ∈ Finset.Ico N₁ N₂, f s := by
  rw [← Finset.sum_range_add_sum_Ico f h]
  ring

/-- Tail of a series whose coefficients satisfy `‖coeff s‖ ≤ K * (G ^ (s + 1) * s!)` for `s < J₂`:
if `G * J₂ * ‖z‖ ≤ 1/2`, the sum over `Ico J₁ J₂` is at most `K * (2 * G * (1/2)^J₁)`. -/
private lemma frozenInner_gevrey_tail_le {J₁ J₂ : ℕ} {K G : ℝ} (hK : 0 ≤ K) (hG : 0 ≤ G)
    (z : ℂ) (hsmall : G * (J₂ : ℝ) * ‖z‖ ≤ 1 / 2) (coeff : ℕ → ℂ)
    (hcoeff : ∀ s : ℕ, s < J₂ → ‖coeff s‖ ≤ K * (G ^ (s + 1) * (s.factorial : ℝ))) :
    ‖∑ s ∈ Finset.Ico J₁ J₂, coeff s * z ^ s‖ ≤ K * (2 * G * (1 / 2 : ℝ) ^ J₁) := by
  have hterm : ∀ s ∈ Finset.Ico J₁ J₂, ‖coeff s * z ^ s‖ ≤ K * (G * (1 / 2 : ℝ) ^ s) := by
    intro s hs
    have hsJ : s < J₂ := (Finset.mem_Ico.mp hs).2
    have hfac : (s.factorial : ℝ) ≤ (J₂ : ℝ) ^ s := by
      have h1 : s.factorial ≤ s ^ s := Nat.factorial_le_pow s
      have h2 : s ^ s ≤ J₂ ^ s := Nat.pow_le_pow_left hsJ.le s
      exact_mod_cast h1.trans h2
    have hq0 : 0 ≤ G * (J₂ : ℝ) * ‖z‖ :=
      mul_nonneg (mul_nonneg hG (Nat.cast_nonneg J₂)) (norm_nonneg z)
    have hpow : (G * (J₂ : ℝ) * ‖z‖) ^ s ≤ (1 / 2 : ℝ) ^ s :=
      pow_le_pow_left₀ hq0 hsmall s
    rw [norm_mul, norm_pow]
    calc ‖coeff s‖ * ‖z‖ ^ s
        ≤ (K * (G ^ (s + 1) * (s.factorial : ℝ))) * ‖z‖ ^ s :=
          mul_le_mul_of_nonneg_right (hcoeff s hsJ) (pow_nonneg (norm_nonneg z) s)
      _ ≤ (K * (G ^ (s + 1) * (J₂ : ℝ) ^ s)) * ‖z‖ ^ s :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfac (pow_nonneg hG _)) hK)
            (pow_nonneg (norm_nonneg z) s)
      _ = K * (G * (G * (J₂ : ℝ) * ‖z‖) ^ s) := by ring
      _ ≤ K * (G * (1 / 2 : ℝ) ^ s) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hG) hK
  have hgeo : ∑ s ∈ Finset.Ico J₁ J₂, (1 / 2 : ℝ) ^ s ≤ 2 * (1 / 2 : ℝ) ^ J₁ := by
    rw [Finset.sum_Ico_eq_sum_range]
    calc ∑ k ∈ Finset.range (J₂ - J₁), (1 / 2 : ℝ) ^ (J₁ + k)
        = (1 / 2 : ℝ) ^ J₁ * ∑ k ∈ Finset.range (J₂ - J₁), (1 / 2 : ℝ) ^ k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => pow_add _ _ _
      _ ≤ (1 / 2 : ℝ) ^ J₁ * 2 :=
          mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (pow_nonneg (by norm_num) _)
      _ = 2 * (1 / 2 : ℝ) ^ J₁ := by ring
  calc ‖∑ s ∈ Finset.Ico J₁ J₂, coeff s * z ^ s‖
      ≤ ∑ s ∈ Finset.Ico J₁ J₂, ‖coeff s * z ^ s‖ := norm_sum_le _ _
    _ ≤ ∑ s ∈ Finset.Ico J₁ J₂, K * (G * (1 / 2 : ℝ) ^ s) := Finset.sum_le_sum hterm
    _ = K * (G * ∑ s ∈ Finset.Ico J₁ J₂, (1 / 2 : ℝ) ^ s) := by
        rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ K * (G * (2 * (1 / 2 : ℝ) ^ J₁)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgeo hG) hK
    _ = K * (2 * G * (1 / 2 : ℝ) ^ J₁) := by ring

/-- Frozen formal sums with a given finite outer range and neighbouring inner orders differ by an
exponentially small amount in the smaller inner anchor, times the Gevrey size of the outer range.

Proof sketch. With `N₁ := binOrderInner … p ≤ N₂ := binOrderInner … p₁` (`p ≤ p₁`), the difference is
`-∑_{r < Nout} zQ^r ∑_{s ∈ Ico N₁ N₂} chargeSeries (formal r s) ζ zq^s`. As in
`exists_frozenInnerFormalSum_bound` (`FrozenInnerFormalBound.lean:24`): the charge-series bound
`exists_chargeSeries_norm_bound 5` and `X.formal_bound` give coefficients `≤ Cs G^{r+s+1} r! s!`, and
`propInner ≤ 1/(8 max 1 G)` with `‖zq‖ ≤ 4/binAnchor p₁` gives `G N₂ ‖zq‖ ≤ 3/8`; so each inner tail is at most
`2 Cs G^{r+1} r! · G (1/2)^{N₁}` (`norm_optimalGevreySum_tail_le` after dividing by `Cs G^r r!`). Sum over `r` and use
`N₁ ≥ (3/4) propInner binAnchor p − 1`: `Kd := 4 Cs G`, `cd := (3/4) propInner log 2`.
Source: `06-additive.tex:1279–1384,1436–1450`. -/
theorem frozenInnerFormalSum_sub_le {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
    (X : AdditiveChargeData K model) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (hπ : π ∈ X.prefactors word sign n') :
    ∃ Kd cd : ℝ, 0 ≤ Kd ∧ 0 < cd ∧
      ∀ (Nout : ℕ) (p p₁ : ℤ), p ≤ p₁ → ∀ (ζ : Fin 5 → ℂ) (w : ComplexSpace a) (zQ zq : ℂ),
        ‖ζ‖ ≤ X.radius → w ∈ X.room → ‖zq‖ ≤ 4 / binAnchor p₁ →
        ‖∑ r ∈ Finset.range Nout, ∑ s ∈ Finset.range (binOrderInner X word sign n' p),
              chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * zQ ^ r * zq ^ s -
            ∑ r ∈ Finset.range Nout, ∑ s ∈ Finset.range (binOrderInner X word sign n' p₁),
              chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * zQ ^ r * zq ^ s‖ ≤
          Kd * (∑ r ∈ Finset.range Nout,
              (X.formal_bound word sign n' π).choose ^ (r + 1) * (r.factorial : ℝ) * ‖zQ‖ ^ r) *
            Real.exp (-(cd * binAnchor p)) := by
  classical
  obtain ⟨Cs, hCs, hseries⟩ := exists_chargeSeries_norm_bound 5
  have hCs0 : 0 ≤ Cs := by linarith
  have hspec := (X.formal_bound word sign n' π).choose_spec
  set G := (X.formal_bound word sign n' π).choose with hGdef
  have hGpos : 0 < G := hspec.1
  have hGbound := hspec.2
  have hprop_le : propInner X word sign n' ≤ 1 / (8 * max 1 G) := by
    unfold propInner
    dsimp only
    refine (min_le_right _ _).trans ?_
    have hmem : min (X.inner_formal word sign n' π).choose_spec.choose (1 / (8 * max 1 G)) ∈
        (X.prefactors word sign n').image fun π' =>
          min (X.inner_formal word sign n' π').choose_spec.choose
            (1 / (8 * max 1 (X.formal_bound word sign n' π').choose)) :=
      Finset.mem_image_of_mem _ hπ
    exact ((Finset.fold_min_le _).mpr (Or.inr ⟨_, hmem, le_refl _⟩)).trans (min_le_right _ _)
  have hprop_pos : 0 < propInner X word sign n' := by
    unfold propInner
    dsimp only
    refine lt_min (by norm_num) (frozenInner_fold_min_pos _ ?_)
    intro r hr
    obtain ⟨π', _, rfl⟩ := Finset.mem_image.mp hr
    exact lt_min (X.inner_formal word sign n' π').choose_spec.choose_spec.2.1
      (div_pos one_pos (mul_pos (by norm_num) (lt_of_lt_of_le one_pos (le_max_left _ _))))
  refine ⟨4 * Cs, (3 / 4) * propInner X word sign n' * Real.log 2, by linarith, ?_, ?_⟩
  · have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact mul_pos (mul_pos (by norm_num) hprop_pos) hlog
  intro Nout p p₁ hp ζ w zQ zq hζ hw hzq
  have hA₁ : 0 < binAnchor p₁ := binAnchor_pos p₁
  have hanchor : binAnchor p ≤ binAnchor p₁ := by
    unfold binAnchor
    apply Real.exp_le_exp.mpr
    have hp' : (p : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp
    linarith
  have hN₁₂ : binOrderInner X word sign n' p ≤ binOrderInner X word sign n' p₁ := by
    unfold binOrderInner
    apply Nat.floor_le_floor
    exact mul_le_mul_of_nonneg_left hanchor (mul_nonneg (by norm_num) hprop_pos.le)
  have hN₂_le : ((binOrderInner X word sign n' p₁ : ℕ) : ℝ) ≤
      (3 / 4) * propInner X word sign n' * binAnchor p₁ := by
    unfold binOrderInner
    exact Nat.floor_le (mul_nonneg (mul_nonneg (by norm_num) hprop_pos.le) hA₁.le)
  have hGP : G * propInner X word sign n' ≤ 1 / 8 := by
    have hMpos : 0 < max 1 G := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hM : G ≤ max 1 G := le_max_right _ _
    calc G * propInner X word sign n' ≤ G * (1 / (8 * max 1 G)) :=
          mul_le_mul_of_nonneg_left hprop_le hGpos.le
      _ ≤ 1 / 8 := by
          rw [mul_one_div, div_le_iff₀ (mul_pos (by norm_num) hMpos)]
          linarith
  have hzq' : ‖zq‖ * binAnchor p₁ ≤ 4 := by
    have h := mul_le_mul_of_nonneg_right hzq hA₁.le
    rwa [div_mul_cancel₀ _ hA₁.ne'] at h
  have hGzq : G * (binOrderInner X word sign n' p₁ : ℝ) * ‖zq‖ ≤ 1 / 2 := by
    have h1 : G * (binOrderInner X word sign n' p₁ : ℝ) * ‖zq‖ ≤
        G * ((3 / 4) * propInner X word sign n' * binAnchor p₁) * ‖zq‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN₂_le hGpos.le) (norm_nonneg _)
    have h2 : G * ((3 / 4) * propInner X word sign n' * binAnchor p₁) * ‖zq‖ =
        (3 / 4) * (G * propInner X word sign n') * (‖zq‖ * binAnchor p₁) := by ring
    have h3 : (3 / 4) * (G * propInner X word sign n') * (‖zq‖ * binAnchor p₁) ≤
        (3 / 4) * (1 / 8) * 4 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hGP (by norm_num)) hzq'
        (mul_nonneg (norm_nonneg _) hA₁.le) (by norm_num)
    linarith
  have hexp : (1 / 2 : ℝ) ^ binOrderInner X word sign n' p ≤
      2 * Real.exp (-(((3 / 4) * propInner X word sign n' * Real.log 2) * binAnchor p)) := by
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hhalf : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
    have hx : (3 / 4) * propInner X word sign n' * binAnchor p <
        ((binOrderInner X word sign n' p : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hxl := mul_lt_mul_of_pos_right hx hlog
    calc (1 / 2 : ℝ) ^ binOrderInner X word sign n' p
        = Real.exp (((binOrderInner X word sign n' p : ℕ) : ℝ) * -Real.log 2) := by
          rw [hhalf, ← Real.exp_nat_mul]
      _ ≤ Real.exp (-(((3 / 4) * propInner X word sign n' * Real.log 2) * binAnchor p) +
            Real.log 2) := Real.exp_le_exp.mpr (by nlinarith [hxl])
      _ = 2 * Real.exp (-(((3 / 4) * propInner X word sign n' * Real.log 2) * binAnchor p)) := by
          rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
          ring
  have hcoeff_r : ∀ r s : ℕ, ‖chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ‖ ≤
      (Cs * G ^ r * (r.factorial : ℝ)) * (G ^ (s + 1) * (s.factorial : ℝ)) := by
    intro r s
    have hMnonneg : 0 ≤ G ^ (r + s + 1) * (r.factorial : ℝ) * (s.factorial : ℝ) :=
      mul_nonneg (mul_nonneg (pow_nonneg hGpos.le _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hcs := hseries X.radius (G ^ (r + s + 1) * (r.factorial : ℝ) * (s.factorial : ℝ))
      (fun κ => X.formal word sign n' π r s κ w) ζ X.radius_positive hMnonneg
      (fun κ => hGbound r s κ w hw) (fun i => (norm_le_pi_norm ζ i).trans hζ)
    calc ‖chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ‖
        ≤ Cs * (G ^ (r + s + 1) * (r.factorial : ℝ) * (s.factorial : ℝ)) := hcs
      _ = (Cs * G ^ r * (r.factorial : ℝ)) * (G ^ (s + 1) * (s.factorial : ℝ)) := by ring
  have hKnonneg : ∀ r : ℕ, 0 ≤ Cs * G ^ r * (r.factorial : ℝ) := fun r =>
    mul_nonneg (mul_nonneg hCs0 (pow_nonneg hGpos.le _)) (Nat.cast_nonneg _)
  have htail_r : ∀ r : ℕ,
      ‖∑ s ∈ Finset.Ico (binOrderInner X word sign n' p) (binOrderInner X word sign n' p₁),
          chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * zq ^ s‖ ≤
        (Cs * G ^ r * (r.factorial : ℝ)) * (2 * G * (1 / 2 : ℝ) ^ binOrderInner X word sign n' p) :=
    fun r => frozenInner_gevrey_tail_le (hKnonneg r) hGpos.le zq hGzq
      (fun s => chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ)
      (fun s _ => hcoeff_r r s)
  have h2G : 0 ≤ 2 * G := by linarith
  have hdiff : ∀ r ∈ Finset.range Nout,
      ‖∑ s ∈ Finset.range (binOrderInner X word sign n' p),
            chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * zQ ^ r * zq ^ s -
          ∑ s ∈ Finset.range (binOrderInner X word sign n' p₁),
            chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * zQ ^ r * zq ^ s‖ ≤
        ‖zQ‖ ^ r * ((Cs * G ^ r * (r.factorial : ℝ)) *
          (2 * G * (2 * Real.exp (-(((3 / 4) * propInner X word sign n' * Real.log 2) *
            binAnchor p))))) := by
    intro r _
    rw [frozenInner_sum_range_sub_eq_neg_Ico _ hN₁₂, norm_neg]
    have hfac : ∑ s ∈ Finset.Ico (binOrderInner X word sign n' p) (binOrderInner X word sign n' p₁),
          chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * zQ ^ r * zq ^ s =
        zQ ^ r * ∑ s ∈ Finset.Ico (binOrderInner X word sign n' p) (binOrderInner X word sign n' p₁),
          chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * zq ^ s := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [hfac, norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_left ((htail_r r).trans ?_) (pow_nonneg (norm_nonneg _) r)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp h2G) (hKnonneg r)
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hdiff).trans (le_of_eq ?_))
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ => by ring

end Hilbert16.AdditiveA
