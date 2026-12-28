import Hilbert16.Blueprint.Elimination.Monomials.AnchorBackgroundJets
import Hilbert16.Blueprint.Elimination.Monomials.AtAnchor
import Hilbert16.Blueprint.Elimination.Monomials.BoundedBackgroundJets
import Hilbert16.Blueprint.Elimination.Monomials.CurrentScaleChart
import Hilbert16.Blueprint.Elimination.Monomials.CurrentWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationNumerics.Basic
import Hilbert16.EliminationNumerics.MonomialAnchors
import Hilbert16.EliminationNumerics.MonomialTools
/-!
# Current scales on a power ball

On the ball of radius `ρ` about the anchor, every scale at or below the first
width scale moves by at most a power of `1 + |log ρ|` times `ρ`, and its
derivatives through a fixed order are bounded by a power of `1 + |log ρ|`.
Both statements follow by downward induction from the free scales, which are
absolute coordinates, through the exact triangular identities
`log Z_i = ∑_{j>i} a_ij Z_j + b_i` with bounded background jets.
-/

noncomputable section

namespace Hilbert16.EliminationNumerics

open Set Filter Metric
open scoped Topology Nat
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m k n : ℕ} {F : FlagSignature m k}

/-- Uniform bounds for finitely many jets of bounded background functions. -/
theorem jets_uniform {N p : ℕ} {f : ℕ → Space N → Space p} {D : ℕ → Set (Space N)}
    (hJ : BoundedBackgroundJets f D) (order : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ l, l ≤ order → ∀ q x, x ∈ D q → ‖iteratedFDeriv ℝ l (f q) x‖ ≤ B := by
  choose B hB h using hJ.bounds
  refine ⟨∑ l ∈ Finset.range (order + 1), B l,
    Finset.sum_nonneg fun l _ => (hB l).le, fun l hl q x hx => ?_⟩
  exact (h l q x hx).trans (Finset.single_le_sum (f := B) (fun j _ => (hB j).le)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hl)))

section Chart

variable (C : CurrentScaleChart F n) (W : CurrentWidth C)

/-- The local room: the width ball about the anchor, with the anchored free
inputs kept within their room at the anchor. -/
def localRoom (q : ℕ) : Set (Space (n + k)) :=
  ball (C.point q) (W.atAnchor q) ∩
    {x | ∀ i ∈ C.anchoredFree, dist (x (Fin.natAdd n i)) (C.point q (Fin.natAdd n i)) < C.freeRoom q}

theorem localRoom_subset_ball (q : ℕ) :
    localRoom C W q ⊆ ball (C.point q) (W.atAnchor q) := inter_subset_left

theorem center_mem_localRoom (q : ℕ) : C.point q ∈ localRoom C W q :=
  ⟨mem_ball_self (atAnchor_pos C W q), fun i _ => by
    rw [dist_self]; exact C.freeRoom_positive q⟩

theorem convex_localRoom (q : ℕ) : Convex ℝ (localRoom C W q) := by
  refine (convex_ball _ _).inter ?_
  intro x hx y hy a b ha hb hab i hi
  have h := (convex_ball (C.point q (Fin.natAdd n i)) (C.freeRoom q))
    (mem_ball.2 (hx i hi)) (mem_ball.2 (hy i hi)) ha hb hab
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mem_ball] using h

theorem eventually_localRoom_subset_domain :
    ∀ᶠ q in atTop, localRoom C W q ⊆ C.domain q := by
  filter_upwards [(atAnchor_tendsto_zero C W).eventually (ge_mem_nhds C.room_positive)]
    with q hq x hx
  exact C.room_inside q x (lt_of_lt_of_le (mem_ball.1 hx.1) hq) hx.2

theorem eventually_small (K : ℝ) (P : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in atTop, K * logLoss C W q ^ P * W.atAnchor q ≤ ε := by
  have h := eventually_logLoss_mul_pow_le (atAnchor_tendsto_zero C W) (atAnchor_pos C W)
    P 1 le_rfl K ε hε
  filter_upwards [h] with q hq
  unfold logLoss; rw [pow_one] at hq; linarith [hq]

/-- Bounded first jets give a Lipschitz bound on the power ball. -/
theorem jets_lipschitz {p : ℕ} {f : ℕ → Space (n + k) → Space p}
    (hJ : BoundedBackgroundJets f C.domain) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ q, localRoom C W q ⊆ C.domain q →
      ∀ x ∈ localRoom C W q,
        ‖f q x - f q (C.point q)‖ ≤ K * W.atAnchor q := by
  obtain ⟨K, hK, hb⟩ := hJ.bounds 1
  refine ⟨K, hK.le, fun q hsub x hx => ?_⟩
  have hdiff : ∀ y ∈ localRoom C W q, DifferentiableAt ℝ (f q) y := fun y hy =>
    ((hJ.smooth q).contDiffAt ((C.domain_open q).mem_nhds (hsub hy))).differentiableAt
      (by simp)
  have hbd : ∀ y ∈ localRoom C W q, ‖fderiv ℝ (f q) y‖ ≤ K := fun y hy => by
    rw [← norm_iteratedFDeriv_one]; exact hb q y (hsub hy)
  have h := (convex_localRoom C W q).norm_image_sub_le_of_norm_fderiv_le hdiff hbd
    (center_mem_localRoom C W q) hx
  calc ‖f q x - f q (C.point q)‖ ≤ K * ‖x - C.point q‖ := h
    _ ≤ K * W.atAnchor q := by
        gcongr; rw [← dist_eq_norm]
        exact (mem_ball.1 hx.1).le

/-- Eventually the power ball lies within any fixed radius of the anchor. -/
theorem eventually_localRoom_dist_lt {r : ℝ} (hr : 0 < r) :
    ∀ᶠ q in atTop, ∀ x ∈ localRoom C W q, dist x (C.point q) < r := by
  filter_upwards [(atAnchor_tendsto_zero C W).eventually (ge_mem_nhds hr)] with q hq x hx
  exact lt_of_lt_of_le (mem_ball.1 hx.1) hq

/-- Bounded first jets near the anchors give a Lipschitz bound on the power ball, for all
large indices. -/
theorem anchor_jets_lipschitz {p : ℕ} {f : ℕ → Space (n + k) → Space p}
    (hJ : AnchorBackgroundJets f C.domain C.point) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ q in atTop, localRoom C W q ⊆ C.domain q →
      ∀ x ∈ localRoom C W q,
        ‖f q x - f q (C.point q)‖ ≤ K * W.atAnchor q := by
  obtain ⟨r, K, hr, hK, hb⟩ := hJ.bounds 1
  refine ⟨K, hK, ?_⟩
  filter_upwards [hb, eventually_localRoom_dist_lt C W hr] with q hbq hball hsub x hx
  have hdiff : ∀ y ∈ localRoom C W q, DifferentiableAt ℝ (f q) y := fun y hy =>
    ((hJ.smooth q).contDiffAt ((C.domain_open q).mem_nhds (hsub hy))).differentiableAt
      (by simp)
  have hbd : ∀ y ∈ localRoom C W q, ‖fderiv ℝ (f q) y‖ ≤ K := fun y hy => by
    rw [← norm_iteratedFDeriv_one]; exact hbq y (hsub hy) (hball y hy) 1 le_rfl
  have h := (convex_localRoom C W q).norm_image_sub_le_of_norm_fderiv_le hdiff hbd
    (center_mem_localRoom C W q) hx
  calc ‖f q x - f q (C.point q)‖ ≤ K * ‖x - C.point q‖ := h
    _ ≤ K * W.atAnchor q := by
        gcongr; rw [← dist_eq_norm]
        exact (mem_ball.1 hx.1).le

/-- Displacement of a scale on the power ball. -/
def PointClaim (i : Fin m) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∃ P : ℕ, ∀ᶠ q in atTop, ∀ x ∈ localRoom C W q,
    |C.scale q x i - anchorScale C q i| ≤ K * logLoss C W q ^ P * W.atAnchor q

theorem pointClaim_mono (i : Fin m) (K K' : ℝ) (P P' : ℕ) (q : ℕ) (hK : 0 ≤ K) (hKK : K ≤ K')
    (hPP : P ≤ P')
    (h : ∀ x ∈ localRoom C W q,
      |C.scale q x i - anchorScale C q i| ≤ K * logLoss C W q ^ P * W.atAnchor q) :
    ∀ x ∈ localRoom C W q,
      |C.scale q x i - anchorScale C q i| ≤ K' * logLoss C W q ^ P' * W.atAnchor q := by
  intro x hx
  refine (h x hx).trans ?_
  have hL := one_le_logLoss C W q
  have hρ := (atAnchor_pos C W q).le
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hKK (pow_le_pow_right₀ hL hPP) (by positivity) (hK.trans hKK)) hρ

theorem scale_at_point (q : ℕ) (i : Fin m) : C.scale q (C.point q) i = anchorScale C q i := by
  simp [anchorScale, C.anchor_scale q]

/-- Every scale at or below the first width scale satisfies the displacement bound. -/
theorem pointClaim_all : ∀ i, W.first ≤ i → PointClaim C W i := by
  obtain ⟨K₀, hK₀, hK₀b⟩ := anchor_scale_bound C W
  obtain ⟨Kb, hKb, hlip⟩ := anchor_jets_lipschitz C W C.background_jets
  refine downward_induction W.first (PointClaim C W) fun i hfi hih => ?_
  by_cases hfree : i ∈ Set.range F.freeNode
  · obtain ⟨i', rfl⟩ := hfree
    refine ⟨1, zero_le_one, 0, ?_⟩
    filter_upwards [eventually_localRoom_subset_domain C W] with q hsub x hx
    rw [← scale_at_point, C.free_scale q x (hsub hx), C.free_scale q _ (hsub (center_mem_localRoom C W q))]
    calc |x (Fin.natAdd n i') - C.point q (Fin.natAdd n i')|
        ≤ ‖x - C.point q‖ := by
          rw [← Pi.sub_apply]; exact norm_le_pi_norm (x - C.point q) _
      _ ≤ W.atAnchor q := by
          rw [← dist_eq_norm]; exact (mem_ball.1 hx.1).le
      _ = 1 * logLoss C W q ^ 0 * W.atAnchor q := by ring
  · obtain ⟨K₁, hK₁, P₁, h₁⟩ := uniformize_bounds (fun j => i < j)
      (fun j K P q => ∀ x ∈ localRoom C W q,
        |C.scale q x j - anchorScale C q j| ≤ K * logLoss C W q ^ P * W.atAnchor q)
      (fun j K K' P P' q hK hKK hPP h => pointClaim_mono C W j K K' P P' q hK hKK hPP h)
      hih
    set A := ∑ j, |F.coefficient i j|
    have hA : 0 ≤ A := Finset.sum_nonneg fun j _ => abs_nonneg _
    set η := A * K₁ + Kb
    have hη : 0 ≤ η := by positivity
    refine ⟨2 * K₀ * η, by positivity, P₁ + 1, ?_⟩
    filter_upwards [eventually_localRoom_subset_domain C W, h₁, hK₀b, eventually_small C W η P₁ one_pos,
      hlip] with q hsub hq hK₀q hsmall hlipq x hx
    have hxD := hsub hx
    have h0D := hsub (center_mem_localRoom C W q)
    have hL := one_le_logLoss C W q
    have hρ := atAnchor_pos C W q
    set ρ := W.atAnchor q
    set Lq := logLoss C W q
    have hdx := C.dependent_scale q x hxD i hfree
    have hd0 := C.dependent_scale q _ h0D i hfree
    simp only [scale_at_point] at hd0
    have hbg : |C.background q x i - C.background q (C.point q) i| ≤ Kb * ρ := by
      have := hlipq hsub x hx
      rw [← Pi.sub_apply] at ⊢
      exact (norm_le_pi_norm _ i).trans this
    have hsum : |∑ j, F.coefficient i j * C.scale q x j - ∑ j, F.coefficient i j * anchorScale C q j|
        ≤ A * (K₁ * Lq ^ P₁ * ρ) := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← mul_sub, abs_mul]
      by_cases hij : i < j
      · exact mul_le_mul_of_nonneg_left (hq j hij x hx) (abs_nonneg _)
      · rw [F.triangular i j (not_lt.1 hij)]; simp
    set δ := Real.log (C.scale q x i) - Real.log (anchorScale C q i)
    have hδ : |δ| ≤ η * Lq ^ P₁ * ρ := by
      have : δ = (∑ j, F.coefficient i j * C.scale q x j -
          ∑ j, F.coefficient i j * anchorScale C q j) +
          (C.background q x i - C.background q (C.point q) i) := by
        simp only [δ, hdx, hd0]; ring
      rw [this]
      refine (abs_add_le _ _).trans ?_
      have hρL : Kb * ρ ≤ Kb * (Lq ^ P₁ * ρ) := by
        gcongr; exact le_mul_of_one_le_left hρ.le (one_le_pow₀ hL)
      calc _ ≤ A * (K₁ * Lq ^ P₁ * ρ) + Kb * ρ := add_le_add hsum hbg
        _ ≤ A * (K₁ * Lq ^ P₁ * ρ) + Kb * (Lq ^ P₁ * ρ) := by linarith
        _ = η * Lq ^ P₁ * ρ := by ring
    have hδ1 : |δ| ≤ 1 := hδ.trans hsmall
    have hZpos := C.positive q x hxD i
    have hZ0pos : 0 < anchorScale C q i := C.flag.positive q i
    have hexp : C.scale q x i = anchorScale C q i * Real.exp δ := by
      simp only [δ]
      rw [Real.exp_sub, Real.exp_log hZpos, Real.exp_log hZ0pos]
      field_simp
    have hZ0 : anchorScale C q i ≤ K₀ * Lq := hK₀q i hfi
    calc |C.scale q x i - anchorScale C q i|
        = anchorScale C q i * |Real.exp δ - 1| := by
          rw [hexp, ← mul_sub_one, abs_mul, abs_of_pos hZ0pos]
      _ ≤ (K₀ * Lq) * (2 * (η * Lq ^ P₁ * ρ)) :=
          mul_le_mul hZ0 ((Real.abs_exp_sub_one_le hδ1).trans (by linarith)) (abs_nonneg _)
            (by positivity)
      _ = 2 * K₀ * η * Lq ^ (P₁ + 1) * ρ := by ring

/-- Jets of a scale through a fixed order on the power ball. -/
def JetClaim (order : ℕ) (i : Fin m) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∃ P : ℕ, ∀ᶠ q in atTop, ∀ x ∈ localRoom C W q,
    ∀ l, 1 ≤ l → l ≤ order →
      ‖iteratedFDeriv ℝ l (fun y => C.scale q y i) x‖ ≤ K * logLoss C W q ^ P

theorem jetClaim_mono (order : ℕ) (i : Fin m) (K K' : ℝ) (P P' : ℕ) (q : ℕ) (hK : 0 ≤ K)
    (hKK : K ≤ K') (hPP : P ≤ P')
    (h : ∀ x ∈ localRoom C W q, ∀ l, 1 ≤ l → l ≤ order →
      ‖iteratedFDeriv ℝ l (fun y => C.scale q y i) x‖ ≤ K * logLoss C W q ^ P) :
    ∀ x ∈ localRoom C W q, ∀ l, 1 ≤ l → l ≤ order →
      ‖iteratedFDeriv ℝ l (fun y => C.scale q y i) x‖ ≤ K' * logLoss C W q ^ P' := by
  intro x hx l h1 h2
  refine (h x hx l h1 h2).trans ?_
  have hL := one_le_logLoss C W q
  exact mul_le_mul hKK (pow_le_pow_right₀ hL hPP) (by positivity) (hK.trans hKK)

theorem scale_component_smooth (q : ℕ) (j : Fin m) :
    ContDiffOn ℝ ⊤ (fun y => C.scale q y j) (C.domain q) :=
  (ContinuousLinearMap.proj j : (Fin m → ℝ) →L[ℝ] ℝ).contDiff.comp_contDiffOn
    (C.scale_smooth q)

theorem background_component_smooth (q : ℕ) (j : Fin m) :
    ContDiffOn ℝ ⊤ (fun y => C.background q y j) (C.domain q) :=
  (ContinuousLinearMap.proj j : (Fin m → ℝ) →L[ℝ] ℝ).contDiff.comp_contDiffOn
    (C.background_jets.smooth q)

/-- Every scale at or below the first width scale satisfies the jet bound. -/
theorem jetClaim_all (order : ℕ) : ∀ i, W.first ≤ i → JetClaim C W order i := by
  obtain ⟨K₀, hK₀, hK₀b⟩ := anchor_scale_bound C W
  obtain ⟨rb, Cb, hrb, hCb, hCbb⟩ := C.background_jets.bounds order
  refine downward_induction W.first (JetClaim C W order) fun i hfi hih => ?_
  by_cases hfree : i ∈ Set.range F.freeNode
  · obtain ⟨i', rfl⟩ := hfree
    refine ⟨1, zero_le_one, 0, ?_⟩
    filter_upwards [eventually_localRoom_subset_domain C W] with q hsub x hx l hl1 _
    have hev : (fun y => C.scale q y (F.freeNode i')) =ᶠ[𝓝 x]
        fun y => y (Fin.natAdd n i') := by
      filter_upwards [(C.domain_open q).mem_nhds (hsub hx)] with y hy
      exact C.free_scale q y hy i'
    rw [(hev.iteratedFDeriv ℝ l).eq_of_nhds, pow_zero, mul_one]
    exact norm_iteratedFDeriv_coord_le _ x hl1
  · obtain ⟨Kp, hKp, Pp, hp⟩ := pointClaim_all C W i hfi
    obtain ⟨K₂, hK₂, P₂, h₂⟩ := uniformize_bounds (fun j => i < j)
      (fun j K P q => ∀ x ∈ localRoom C W q, ∀ l, 1 ≤ l → l ≤ order →
        ‖iteratedFDeriv ℝ l (fun y => C.scale q y j) x‖ ≤ K * logLoss C W q ^ P)
      (fun j K K' P P' q hK hKK hPP h => jetClaim_mono C W order j K K' P P' q hK hKK hPP h)
      hih
    set A := ∑ j, |F.coefficient i j|
    have hA : 0 ≤ A := Finset.sum_nonneg fun j _ => abs_nonneg _
    set G := A * K₂ + Cb + 1
    have hG : 1 ≤ G := by have : 0 ≤ A * K₂ := by positivity
                          linarith
    refine ⟨(order ! : ℝ) * (K₀ + 1) * G ^ order, by positivity, 1 + P₂ * order, ?_⟩
    filter_upwards [eventually_localRoom_subset_domain C W, hp, h₂, hK₀b,
      eventually_small C W Kp Pp one_pos, hCbb, eventually_localRoom_dist_lt C W hrb]
      with q hsub hpq hq hK₀q hsmall hCbq hball x hx l hl1 hl2
    have hxD := hsub hx
    have hL := one_le_logLoss C W q
    set Lq := logLoss C W q
    have hopen := C.domain_open q
    set h : Space (n + k) → ℝ :=
      fun y => ∑ j, F.coefficient i j * C.scale q y j + C.background q y i with hhdef
    have hev : (fun y => C.scale q y i) =ᶠ[𝓝 x] (Real.exp ∘ h) := by
      filter_upwards [hopen.mem_nhds hxD] with y hy
      have := C.dependent_scale q y hy i hfree
      simp only [Function.comp, hhdef]
      rw [← this, Real.exp_log (C.positive q y hy i)]
    have hsum_s : ContDiffOn ℝ ⊤ (fun y => ∑ j, F.coefficient i j * C.scale q y j)
        (C.domain q) :=
      ContDiffOn.sum fun j _ => contDiffOn_const.mul (scale_component_smooth C q j)
    have hhs : ContDiffOn ℝ ⊤ h (C.domain q) := hsum_s.add (background_component_smooth C q i)
    -- The value bound for the exponential factor.
    have hZx : C.scale q x i ≤ (K₀ + 1) * Lq := by
      have h1 := hpq x hx
      have h2 := hK₀q i hfi
      have h3 : C.scale q x i ≤ anchorScale C q i + 1 := by
        have := (abs_le.1 h1).2; linarith
      nlinarith
    have hexpx : Real.exp (h x) = C.scale q x i := by
      rw [hhdef]; simp only
      rw [← C.dependent_scale q x hxD i hfree, Real.exp_log (C.positive q x hxD i)]
    -- Jet bound for `h`.
    set D := G * Lq ^ P₂ with hDdef
    have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le hG (one_le_pow₀ hL)
    have hDh : ∀ l', 1 ≤ l' → l' ≤ l →
        ‖iteratedFDerivWithin ℝ l' h (C.domain q) x‖ ≤ D ^ l' := by
      intro l' h1 h2
      have hs : UniqueDiffOn ℝ (C.domain q) := hopen.uniqueDiffOn
      have hsum_cd : ContDiffWithinAt ℝ l'
          (fun y => ∑ j, F.coefficient i j * C.scale q y j) (C.domain q) x :=
        (hsum_s x hxD).of_le (by simp)
      have hbg_cd : ContDiffWithinAt ℝ l' (fun y => C.background q y i) (C.domain q) x :=
        ((background_component_smooth C q i) x hxD).of_le (by simp)
      rw [hhdef, fun_iteratedFDerivWithin_add_apply hsum_cd hbg_cd hs hxD]
      refine (norm_add_le _ _).trans ?_
      have h_lin := norm_iteratedFDerivWithin_lincomb_le (l := l') Finset.univ (F.coefficient i)
        (fun j y => C.scale q y j) hs hxD (fun j _ =>
          ((scale_component_smooth C q j) x hxD).of_le (by simp))
      have hterm : ∀ j, |F.coefficient i j| *
          ‖iteratedFDerivWithin ℝ l' (fun y => C.scale q y j) (C.domain q) x‖ ≤
            |F.coefficient i j| * (K₂ * Lq ^ P₂) := by
        intro j
        by_cases hij : i < j
        · rw [iteratedFDerivWithin_of_isOpen l' hopen hxD]
          exact mul_le_mul_of_nonneg_left (hq j hij x hx l' h1 (h2.trans hl2)) (abs_nonneg _)
        · rw [F.triangular i j (not_lt.1 hij)]; simp
      have hbgb : ‖iteratedFDerivWithin ℝ l' (fun y => C.background q y i) (C.domain q) x‖ ≤ Cb := by
        rw [iteratedFDerivWithin_of_isOpen l' hopen hxD]
        exact (norm_iteratedFDeriv_component_le
          ((C.background_jets.smooth q).contDiffAt (hopen.mem_nhds hxD)) (by simp) i).trans
          (hCbq x hxD (hball x hx) l' (h2.trans hl2))
      have hLP : 1 ≤ Lq ^ P₂ := one_le_pow₀ hL
      calc _ ≤ ∑ j, |F.coefficient i j| * (K₂ * Lq ^ P₂) + Cb :=
            add_le_add (h_lin.trans (Finset.sum_le_sum fun j _ => hterm j)) hbgb
        _ = A * K₂ * Lq ^ P₂ + Cb := by rw [← Finset.sum_mul]; ring
        _ ≤ D := by
            rw [hDdef]
            have : Cb ≤ Cb * Lq ^ P₂ := le_mul_of_one_le_right hCb hLP
            nlinarith
        _ ≤ D ^ l' := le_self_pow₀ hD1 (by omega)
    have hcomp := norm_iteratedFDerivWithin_comp_le (g := Real.exp) (f := h) (n := l)
      (N := ⊤) Real.contDiff_exp.contDiffOn hhs (by simp) uniqueDiffOn_univ hopen.uniqueDiffOn
      (mapsTo_univ _ _) hxD (C := (K₀ + 1) * Lq)
      (fun i' _ => by
        rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_exp, hexpx]; exact hZx)
      hDh
    rw [(hev.iteratedFDeriv ℝ l).eq_of_nhds, ← iteratedFDerivWithin_of_isOpen l hopen hxD]
    calc ‖iteratedFDerivWithin ℝ l (Real.exp ∘ h) (C.domain q) x‖
        ≤ l ! * ((K₀ + 1) * Lq) * D ^ l := hcomp
      _ ≤ order ! * ((K₀ + 1) * Lq) * D ^ order := by
          have hf : ((l ! : ℕ) : ℝ) ≤ (order ! : ℝ) := by exact_mod_cast Nat.factorial_le hl2
          have hDp : D ^ l ≤ D ^ order := pow_le_pow_right₀ hD1 hl2
          have : 0 ≤ (K₀ + 1) * Lq := by positivity
          gcongr
      _ = (order ! : ℝ) * (K₀ + 1) * G ^ order * Lq ^ (1 + P₂ * order) := by
          rw [hDdef, mul_pow, ← pow_mul]; ring

end Chart

end Hilbert16.EliminationNumerics
