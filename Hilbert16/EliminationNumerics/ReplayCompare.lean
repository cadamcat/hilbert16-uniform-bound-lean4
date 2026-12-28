import Mathlib.Analysis.Normed.Operator.Prod
import Hilbert16.Blueprint.Elimination.CommonDomains.UnknownBlock
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationNumerics.Blocks
import Hilbert16.EliminationNumerics.InverseDerivatives
import Hilbert16.EliminationNumerics.ReplayBranch
import Hilbert16.EliminationNumerics.ReplayInverse
import Hilbert16.EliminationNumerics.ReplayMap
import Hilbert16.EliminationNumerics.Slices
/-!
# Derivative comparison of the replayed branch

Both the replayed branch and the center root are values of the inverse graph
map: `B x = h(x, 0)` and `R x = h(x, w x)` in the unknown block, where
`w = (Ψ - Φ)(x, R x)` is small with all its derivatives. Writing
`w = ε ŵ` with `ŵ` of bounded jets, the difference is a slice difference of
`Γ(x, s) = h(x, s ŵ x)` over `s ∈ [0, ε]`, hence `O(ε)` in every fixed
derivative.
-/

noncomputable section

namespace Hilbert16.EliminationNumerics

open Set Filter Metric ContinuousLinearMap
open scoped Topology Nat
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {n p K : ℕ}

namespace ReplayInput

variable (I : ReplayInput n p K)

/-- The graph of the center root. -/
def ψ (x : Space n) : Space (n + p) := Fin.append x (I.root x)

theorem ψ_eq : I.ψ = fun x => srcIncl n p x + unkIncl n p (I.root x) := by
  funext x; rw [ψ, append_eq_add]

theorem ψ_contDiffOn (N : WithTop ℕ∞) : ContDiffOn ℝ N I.ψ (ball I.x₀ I.Sx) := by
  rw [ψ_eq]
  exact (srcIncl n p).contDiff.contDiffOn.add
    ((unkIncl n p).contDiff.comp_contDiffOn (I.root_contDiffOn N))

theorem ψ_bound {i : ℕ} (hi1 : 1 ≤ i) (hiK : i ≤ K) {x : Space n} (hx : x ∈ ball I.x₀ I.Sx) :
    ‖iteratedFDeriv ℝ i I.ψ x‖ ≤ 1 + I.ΛR := by
  have hR : ContDiffAt ℝ i I.root x :=
    (I.root_contDiffOn i).contDiffAt (isOpen_ball.mem_nhds hx)
  have h1 : ContDiffAt ℝ i (fun x => srcIncl n p x) x := (srcIncl n p).contDiff.contDiffAt
  have h2 : ContDiffAt ℝ i (fun x => unkIncl n p (I.root x)) x :=
    (unkIncl n p).contDiff.contDiffAt.comp x hR
  rw [ψ_eq, fun_iteratedFDeriv_add_apply h1 h2]
  have hA : ‖iteratedFDeriv ℝ i (fun x => srcIncl n p x) x‖ ≤ 1 :=
    (norm_iteratedFDeriv_clm_le (srcIncl n p) x hi1).trans norm_srcIncl_le
  have hB : ‖iteratedFDeriv ℝ i (fun x => unkIncl n p (I.root x)) x‖ ≤ I.ΛR := by
    refine ((unkIncl n p).norm_iteratedFDeriv_comp_left hR le_rfl).trans ?_
    have := I.R_bound i hi1 hiK x hx
    have := norm_unkIncl_le (n := n) (p := p)
    have := norm_nonneg (iteratedFDeriv ℝ i I.root x)
    nlinarith
  exact (norm_add_le _ _).trans (add_le_add hA hB)

theorem E_contDiffOn (N : WithTop ℕ∞) :
    ContDiffOn ℝ N (fun y => I.Ψ y - I.Φ y) (I.domΦ ∩ I.domΨ) :=
  ((I.Ψ_contDiffOn N).mono inter_subset_right).sub ((I.Φ_contDiffOn N).mono inter_subset_left)

theorem w_contDiffOn (N : WithTop ℕ∞) : ContDiffOn ℝ N I.w (ball I.x₀ I.Sx) :=
  (I.Ψ_contDiffOn N).comp (I.ψ_contDiffOn N) fun x hx => I.tubeΨ (I.root_mem_tube hx)

theorem w_eventuallyEq {x : Space n} (hx : x ∈ ball I.x₀ I.Sx) :
    I.w =ᶠ[𝓝 x] (fun y => I.Ψ y - I.Φ y) ∘ I.ψ := by
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  simp [w, ψ, I.root_eq y hy]

theorem w_bound {l : ℕ} (hl : l ≤ K) {x : Space n} (hx : x ∈ ball I.x₀ I.Sx) :
    ‖iteratedFDeriv ℝ l I.w x‖ ≤ l ! * I.ε * (1 + I.ΛR) ^ l := by
  rw [((I.w_eventuallyEq hx).iteratedFDeriv ℝ l).eq_of_nhds,
    ← iteratedFDerivWithin_of_isOpen l isOpen_ball hx]
  have hmaps : MapsTo I.ψ (ball I.x₀ I.Sx) (I.domΦ ∩ I.domΨ) := fun y hy =>
    I.tube_sub (I.root_mem_tube hy)
  refine norm_iteratedFDerivWithin_comp_le (N := (l : WithTop ℕ∞)) (I.E_contDiffOn l)
    (I.ψ_contDiffOn l) le_rfl I.domΦΨ_open.uniqueDiffOn isOpen_ball.uniqueDiffOn hmaps hx
    (fun i hi => ?_) (fun i hi1 hi2 => ?_)
  · rw [iteratedFDerivWithin_of_isOpen i I.domΦΨ_open (hmaps hx)]
    exact I.E_bound i (hi.trans hl) _ (I.root_mem_tube hx)
  · rw [iteratedFDerivWithin_of_isOpen i isOpen_ball hx]
    exact (I.ψ_bound hi1 (hi2.trans hl) hx).trans (le_self_pow₀ (by linarith [I.ΛR_ge])
      (by omega))

/-- The normalized perturbation along the center root. -/
def wHat (x : Space n) : Space p := I.ε⁻¹ • I.w x

theorem wHat_contDiffOn (N : WithTop ℕ∞) : ContDiffOn ℝ N I.wHat (ball I.x₀ I.Sx) :=
  (I.w_contDiffOn N).const_smul I.ε⁻¹

theorem wHat_bound {l : ℕ} (hl : l ≤ K) {x : Space n} (hx : x ∈ ball I.x₀ I.Sx) :
    ‖iteratedFDeriv ℝ l I.wHat x‖ ≤ K ! * (1 + I.ΛR) ^ K := by
  have hw : ContDiffAt ℝ l I.w x := (I.w_contDiffOn l).contDiffAt (isOpen_ball.mem_nhds hx)
  have hfun : I.wHat = I.ε⁻¹ • I.w := by funext y; rfl
  rw [hfun, iteratedFDeriv_const_smul_apply hw, norm_smul, norm_inv, Real.norm_eq_abs,
    abs_of_pos I.ε_pos]
  have h1 := I.w_bound hl hx
  have hε := I.ε_pos
  calc I.ε⁻¹ * ‖iteratedFDeriv ℝ l I.w x‖ ≤ I.ε⁻¹ * (l ! * I.ε * (1 + I.ΛR) ^ l) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = l ! * (1 + I.ΛR) ^ l := by field_simp
    _ ≤ K ! * (1 + I.ΛR) ^ K := by
        have hf : ((l ! : ℕ) : ℝ) ≤ (K ! : ℝ) := by exact_mod_cast Nat.factorial_le hl
        have hp : (1 + I.ΛR) ^ l ≤ (1 + I.ΛR) ^ K :=
          pow_le_pow_right₀ (by linarith [I.ΛR_ge]) hl
        have hp0 : 0 ≤ (1 + I.ΛR) ^ l := by have := I.ΛR_ge; positivity
        exact mul_le_mul hf hp hp0 (by positivity)

/-- The slice parametrization `(x, s) ↦ (x, s ŵ x)`. -/
def Λs (z : Space n × ℝ) : Space (n + p) := Fin.append z.1 (z.2 • I.wHat z.1)

theorem Λs_eq : I.Λs = fun z => srcIncl n p z.1 + unkIncl n p (z.2 • I.wHat z.1) := by
  funext z; rw [Λs, append_eq_add]

/-- A bound for the jets of the slice parametrization. -/
def ΛsBound : ℝ := 1 + 2 ^ (K + 1) * (K ! * (1 + I.ΛR) ^ K)

theorem one_le_ΛsBound : 1 ≤ I.ΛsBound := by
  unfold ΛsBound
  have : 0 ≤ (2 : ℝ) ^ (K + 1) * (K ! * (1 + I.ΛR) ^ K) := by
    have := I.ΛR_ge; positivity
  linarith

/-- The open set on which the slice parametrization is smooth. -/
def Os : Set (Space n × ℝ) := Prod.fst ⁻¹' ball I.x₀ I.Sx

theorem Os_open : IsOpen I.Os := isOpen_ball.preimage continuous_fst

theorem Λs_contDiffOn (N : WithTop ℕ∞) : ContDiffOn ℝ N I.Λs I.Os := by
  rw [Λs_eq]
  have h1 : ContDiffOn ℝ N (fun z : Space n × ℝ => srcIncl n p z.1) I.Os :=
    ((srcIncl n p).contDiff.comp contDiff_fst).contDiffOn
  have h2 : ContDiffOn ℝ N (fun z : Space n × ℝ => z.2 • I.wHat z.1) I.Os :=
    contDiff_snd.contDiffOn.smul ((I.wHat_contDiffOn N).comp contDiff_fst.contDiffOn
      fun z hz => hz)
  exact h1.add ((unkIncl n p).contDiff.comp_contDiffOn h2)

theorem Λs_bound {i : ℕ} (hi1 : 1 ≤ i) (hiK : i ≤ K) {z : Space n × ℝ} (hz : z ∈ I.Os)
    (hz2 : |z.2| ≤ 2) : ‖iteratedFDeriv ℝ i I.Λs z‖ ≤ I.ΛsBound := by
  have hO := I.Os_open
  have hs : UniqueDiffOn ℝ I.Os := hO.uniqueDiffOn
  have hsnd : ContDiffOn ℝ i (fun z : Space n × ℝ => z.2) I.Os := contDiff_snd.contDiffOn
  have hw : ContDiffOn ℝ i (fun z : Space n × ℝ => I.wHat z.1) I.Os :=
    (I.wHat_contDiffOn i).comp contDiff_fst.contDiffOn fun z hz => hz
  have h1 : ContDiffAt ℝ i (fun z : Space n × ℝ => srcIncl n p z.1) z :=
    ((srcIncl n p).contDiff.comp contDiff_fst).contDiffAt
  have h2' : ContDiffOn ℝ i (fun z : Space n × ℝ => z.2 • I.wHat z.1) I.Os := hsnd.smul hw
  have h2 : ContDiffAt ℝ i (fun z : Space n × ℝ => unkIncl n p (z.2 • I.wHat z.1)) z :=
    (unkIncl n p).contDiff.contDiffAt.comp z (h2'.contDiffAt (hO.mem_nhds hz))
  rw [Λs_eq, fun_iteratedFDeriv_add_apply h1 h2]
  have hA : ‖iteratedFDeriv ℝ i (fun z : Space n × ℝ => srcIncl n p z.1) z‖ ≤ 1 := by
    have := norm_iteratedFDeriv_clm_le (srcIncl n p ∘L ContinuousLinearMap.fst ℝ (Space n) ℝ)
      z hi1
    refine this.trans ((opNorm_comp_le _ _).trans ?_)
    have := norm_srcIncl_le (n := n) (p := p)
    have := ContinuousLinearMap.norm_fst_le ℝ (Space n) ℝ
    have := norm_nonneg (srcIncl n p)
    nlinarith
  -- The product rule for `s • ŵ x`.
  set Cw : ℝ := K ! * (1 + I.ΛR) ^ K
  have hCw : 0 ≤ Cw := by have := I.ΛR_ge; positivity
  have hsndb : ∀ l, ‖iteratedFDerivWithin ℝ l (fun z : Space n × ℝ => z.2) I.Os z‖ ≤ 2 := by
    intro l
    rw [iteratedFDerivWithin_of_isOpen l hO hz]
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · subst h0; rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact hz2
    · have := norm_iteratedFDeriv_clm_le (ContinuousLinearMap.snd ℝ (Space n) ℝ) z hpos
      exact this.trans ((ContinuousLinearMap.norm_snd_le ℝ (Space n) ℝ).trans (by norm_num))
  have hwb : ∀ l, l ≤ K →
      ‖iteratedFDerivWithin ℝ l (fun z : Space n × ℝ => I.wHat z.1) I.Os z‖ ≤ Cw := by
    intro l hl
    have hcomp := (ContinuousLinearMap.fst ℝ (Space n) ℝ).iteratedFDerivWithin_comp_right
      (I.wHat_contDiffOn l) isOpen_ball.uniqueDiffOn hs hz (le_refl (l : WithTop ℕ∞))
    have hcomp' : iteratedFDerivWithin ℝ l (fun z : Space n × ℝ => I.wHat z.1) I.Os z =
        (iteratedFDerivWithin ℝ l I.wHat (ball I.x₀ I.Sx) z.1).compContinuousLinearMap
          fun _ => ContinuousLinearMap.fst ℝ (Space n) ℝ := hcomp
    rw [hcomp']
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [iteratedFDerivWithin_of_isOpen l isOpen_ball hz]
    have hp : ∏ _i : Fin l, ‖ContinuousLinearMap.fst ℝ (Space n) ℝ‖ ≤ 1 := by
      rw [Finset.prod_const]
      exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ (Space n) ℝ)
    have hb := I.wHat_bound hl hz
    have := norm_nonneg (iteratedFDeriv ℝ l I.wHat z.1)
    nlinarith
  have hsm := norm_iteratedFDerivWithin_smul_le hsnd hw hs hz (n := i) le_rfl
  rw [iteratedFDerivWithin_of_isOpen i hO hz] at hsm
  have hsum : ∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ) *
      ‖iteratedFDerivWithin ℝ l (fun z : Space n × ℝ => z.2) I.Os z‖ *
      ‖iteratedFDerivWithin ℝ (i - l) (fun z : Space n × ℝ => I.wHat z.1) I.Os z‖ ≤
      2 ^ (K + 1) * Cw := by
    calc _ ≤ ∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ) * 2 * Cw := by
          refine Finset.sum_le_sum fun l _ => ?_
          have h1 := hsndb l
          have h2 := hwb (i - l) (by omega)
          have h0 : (0 : ℝ) ≤ i.choose l := Nat.cast_nonneg _
          have h3 := norm_nonneg (iteratedFDerivWithin ℝ l (fun z : Space n × ℝ => z.2) I.Os z)
          have h4 := norm_nonneg
            (iteratedFDerivWithin ℝ (i - l) (fun z : Space n × ℝ => I.wHat z.1) I.Os z)
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 h0) h2 h4 (by positivity)
      _ = 2 ^ i * 2 * Cw := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          congr 2
          exact_mod_cast Nat.sum_range_choose i
      _ ≤ 2 ^ (K + 1) * Cw := by
          have : (2 : ℝ) ^ i * 2 ≤ 2 ^ (K + 1) := by
            rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by omega)
          nlinarith
  have hB : ‖iteratedFDeriv ℝ i (fun z : Space n × ℝ => unkIncl n p (z.2 • I.wHat z.1)) z‖ ≤
      2 ^ (K + 1) * Cw := by
    refine ((unkIncl n p).norm_iteratedFDeriv_comp_left (h2'.contDiffAt (hO.mem_nhds hz))
      le_rfl).trans ?_
    have := norm_unkIncl_le (n := n) (p := p)
    have := norm_nonneg (iteratedFDeriv ℝ i (fun z : Space n × ℝ => z.2 • I.wHat z.1) z)
    have h5 := hsm.trans hsum
    nlinarith
  unfold ΛsBound
  exact (norm_add_le _ _).trans (add_le_add hA hB)

end ReplayInput

/-- A bound for the inverse graph map in the unknown block, through order `K`. -/
def hBound (I : ReplayInput n p K) (CΨ ρ : ℝ) : ℝ :=
  I.ΛR + ρ + ∑ l ∈ Finset.range (K + 1), (inverseKappa CΨ l * (I.lG * I.ΛG) ^ l) ^ l

/-- The constant in the derivative comparison. -/
def compareConst (I : ReplayInput n p K) (CΨ ρ : ℝ) : ℝ :=
  K ! * hBound I CΨ ρ * I.ΛsBound ^ K

theorem branch_comparison (I : ReplayInput n p K) {CΨ ρ : ℝ} (H : GraphInverse I CΨ ρ)
    {k : ℕ} (hkK : k + 1 ≤ K) (hρ : 0 < ρ) (hρx : ρ ≤ I.Sx) {σ : ℝ} (hσ : 0 < σ)
    (hσV : σ ≤ ρ / (4 * I.lG)) (hεV : 3 * I.ε < ρ / (4 * I.lG)) (hε1 : I.ε ≤ 1)
    (hrep : ∀ y ∈ ball I.x₀ σ, I.root y = unknownBlock (H.h (Fin.append y (I.w y)))) :
    ∀ x ∈ ball I.x₀ σ, ∀ j, j ≤ k →
      ‖iteratedFDeriv ℝ j (fun y => unknownBlock (H.h (Fin.append y 0)) - I.root y) x‖ ≤
        compareConst I CΨ ρ * I.ε := by
  have hε := I.ε_pos
  have hlG := I.one_le_lG
  have hσx : σ ≤ I.Sx := by
    have : ρ / (4 * I.lG) ≤ ρ := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  set U := ball I.x₀ σ with hUdef
  set O := U ×ˢ Ioo (-I.ε) (2 * I.ε) with hOdef
  have hO : IsOpen O := isOpen_ball.prod isOpen_Ioo
  set V := ball (I.G I.z₀) (ρ / (4 * I.lG)) with hVdef
  have hOs : O ⊆ I.Os := fun z hz => ball_subset_ball hσx hz.1
  have hGz₀ : I.G I.z₀ = Fin.append I.x₀ (I.Ψ I.z₀) := I.G_append _ _
  have hΨz₀ : ‖I.Ψ I.z₀‖ ≤ I.ε := I.norm_Ψ_le I.z₀_mem_tube I.Φ_z₀
  have hmaps : MapsTo I.Λs O V := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := hz
    rw [hVdef, mem_ball, hGz₀]
    refine lt_of_le_of_lt (ReplayInput.dist_append_le _ _ _ _) (max_lt ?_ ?_)
    · exact lt_of_lt_of_le (mem_ball.1 hz1) hσV
    · rw [dist_eq_norm]
      have hw := I.norm_w_le (ball_subset_ball hσx hz1)
      have hs : |z.2| ≤ 2 * I.ε := by
        rw [abs_le]; constructor <;> linarith [hz2.1, hz2.2]
      have hsw : ‖z.2 • I.wHat z.1‖ ≤ 2 * I.ε := by
        rw [ReplayInput.wHat, smul_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv,
          abs_of_pos hε]
        calc |z.2| * I.ε⁻¹ * ‖I.w z.1‖ ≤ (2 * I.ε) * I.ε⁻¹ * I.ε := by
              gcongr
          _ = 2 * I.ε := by field_simp
      linarith [norm_sub_le (z.2 • I.wHat z.1) (I.Ψ I.z₀)]
  set g : Space (n + p) → Space p := fun y => unknownBlock (H.h y) - I.root I.x₀ with hgdef
  have hg : ContDiffOn ℝ K g V :=
    ((unkProj n p).contDiff.comp_contDiffOn H.smooth).sub contDiffOn_const
  set Γ : Space n × ℝ → Space p := g ∘ I.Λs with hΓdef
  have hΓs : ContDiffOn ℝ K Γ O := hg.comp ((I.Λs_contDiffOn K).mono hOs) hmaps
  have hgb : ∀ l, l ≤ K → ∀ y ∈ V, ‖iteratedFDerivWithin ℝ l g V y‖ ≤ hBound I CΨ ρ := by
    intro l hl y hy
    rw [iteratedFDerivWithin_of_isOpen l isOpen_ball hy]
    have hsum_nonneg : 0 ≤ ∑ l ∈ Finset.range (K + 1),
        (inverseKappa CΨ l * (I.lG * I.ΛG) ^ l) ^ l := by
      refine Finset.sum_nonneg fun l' hl' => ?_
      by_cases h0 : l' = 0
      · subst h0; simp
      · have := H.deriv_bound l' (by omega) (by simp at hl'; omega) _ (mem_ball_self
          (by have := I.one_le_lG; positivity))
        exact le_trans (norm_nonneg _) this
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · subst h0
      rw [norm_iteratedFDeriv_zero]
      have hy' := H.maps y hy
      have h1 : ‖g y‖ < ρ := by
        have : g y = unknownBlock (H.h y - I.z₀) := by
          simp [hgdef, unknownBlock_sub, ReplayInput.z₀]
        rw [this]
        exact lt_of_le_of_lt (norm_unknownBlock_le _) (by rw [← dist_eq_norm]; exact hy')
      have h2 := I.ΛR_ge
      unfold hBound
      linarith
    · have hhy : ContDiffAt ℝ l H.h y := (H.smooth.of_le (by exact_mod_cast hl)).contDiffAt
        (isOpen_ball.mem_nhds hy)
      have hshift : iteratedFDeriv ℝ l g y =
          iteratedFDeriv ℝ l (fun y => unknownBlock (H.h y)) y := by
        have hu : ContDiffAt ℝ l (fun y => unknownBlock (H.h y)) y :=
          (unkProj n p).contDiff.contDiffAt.comp y hhy
        rw [hgdef, fun_iteratedFDeriv_sub_apply hu contDiffAt_const,
          iteratedFDeriv_const_of_ne (Nat.pos_iff_ne_zero.mp hpos), Pi.zero_apply, sub_zero]
      have h1 := (unkProj n p).norm_iteratedFDeriv_comp_left hhy le_rfl
      have h2 := H.deriv_bound l hpos hl y hy
      have h3 : (inverseKappa CΨ l * (I.lG * I.ΛG) ^ l) ^ l ≤ ∑ l ∈ Finset.range (K + 1),
          (inverseKappa CΨ l * (I.lG * I.ΛG) ^ l) ^ l := by
        refine Finset.single_le_sum (f := fun l => (inverseKappa CΨ l * (I.lG * I.ΛG) ^ l) ^ l)
          (fun l' hl' => ?_) (Finset.mem_range.2 (by omega))
        by_cases h0 : l' = 0
        · subst h0; simp
        · have := H.deriv_bound l' (by omega) (by simp at hl'; omega) _ (mem_ball_self
            (by have := I.one_le_lG; positivity))
          exact le_trans (norm_nonneg _) this
      have h4 := norm_unkProj_le (n := n) (p := p)
      have h5 := norm_nonneg (iteratedFDeriv ℝ l H.h y)
      have h6 : ‖iteratedFDeriv ℝ l g y‖ ≤ ‖iteratedFDeriv ℝ l H.h y‖ := by
        rw [hshift]
        refine h1.trans ?_
        nlinarith [norm_nonneg (unkProj n p)]
      have h7 := I.ΛR_ge
      unfold hBound
      linarith
  have hΓb : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ z ∈ O, ‖iteratedFDeriv ℝ i Γ z‖ ≤ compareConst I CΨ ρ := by
    intro i hi1 hi2 z hz
    rw [← iteratedFDerivWithin_of_isOpen i hO hz]
    have hz2 : |z.2| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [hz.2.1, hz.2.2]
    have hcomp := norm_iteratedFDerivWithin_comp_le (N := (K : WithTop ℕ∞)) hg
      ((I.Λs_contDiffOn K).mono hOs) (by exact_mod_cast (hi2.trans hkK)) isOpen_ball.uniqueDiffOn
      hO.uniqueDiffOn hmaps hz (C := hBound I CΨ ρ) (D := I.ΛsBound)
      (fun l hl => hgb l (by omega) _ (hmaps hz))
      (fun l hl1 hl2 => by
        rw [iteratedFDerivWithin_of_isOpen l hO hz]
        exact (I.Λs_bound hl1 (by omega) (hOs hz) hz2).trans
          (le_self_pow₀ I.one_le_ΛsBound (by omega)))
    refine hcomp.trans ?_
    have hB0 : 0 ≤ hBound I CΨ ρ := le_trans (norm_nonneg _)
      (hgb 0 (Nat.zero_le _) _ (hmaps hz))
    unfold compareConst
    have hf : ((i ! : ℕ) : ℝ) ≤ (K ! : ℝ) := by exact_mod_cast Nat.factorial_le (by omega)
    have hp : I.ΛsBound ^ i ≤ I.ΛsBound ^ K :=
      pow_le_pow_right₀ I.one_le_ΛsBound (by omega)
    have hp0 : 0 ≤ I.ΛsBound ^ i := by have := I.one_le_ΛsBound; positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_right hf hB0) hp hp0 (by positivity)
  have hUo : IsOpen U := isOpen_ball
  have hΓk : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) Γ (U ×ˢ Ioo (-I.ε) (2 * I.ε)) :=
    hΓs.of_le (by exact_mod_cast hkK)
  intro x hx j hj
  have hev : (fun y => unknownBlock (H.h (Fin.append y 0)) - I.root y) =ᶠ[𝓝 x]
      -(fun y => Γ (y, I.ε) - Γ (y, 0)) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    have h1 : Γ (y, I.ε) = I.root y - I.root I.x₀ := by
      rw [hrep y hy]
      simp only [hΓdef, hgdef, Function.comp, ReplayInput.Λs, ReplayInput.wHat, smul_smul,
        mul_inv_cancel₀ hε.ne', one_smul]
    have h2 : Γ (y, 0) = unknownBlock (H.h (Fin.append y 0)) - I.root I.x₀ := by
      simp [hΓdef, hgdef, Function.comp, ReplayInput.Λs]
    simp only [Pi.neg_apply, h1, h2, neg_sub, sub_sub_sub_cancel_right]
  rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_neg_apply, norm_neg]
  exact norm_iteratedFDeriv_slice_sub_le hUo hε hΓk hΓb x hx j hj

end Hilbert16.EliminationNumerics
