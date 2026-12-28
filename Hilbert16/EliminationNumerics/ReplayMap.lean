import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Hilbert16.Blueprint.Elimination.CommonDomains.RootTube
import Hilbert16.Blueprint.Elimination.CommonDomains.SourceBlock
import Hilbert16.Blueprint.Elimination.CommonDomains.UnknownBlock
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationNumerics.Blocks
import Hilbert16.EliminationNumerics.InverseDerivatives
import Hilbert16.EliminationNumerics.LocalInverse
/-!
# The graph map of a perturbed implicit equation

For a center root `R` of `Φ(x, v) = 0` and a perturbed field `Ψ`, the map
`G(x, v) = (x, Ψ(x, v))` has an explicit block inverse for its Jacobian at
`(x₀, R x₀)` once the unknown block of `DΨ` is close to the center Jacobian.
All quantities are explicit real numbers here; the power-law dependence on a
numerical width is imposed later.
-/

noncomputable section

namespace Hilbert16.EliminationNumerics

open Set Filter Metric ContinuousLinearMap
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {n p : ℕ}

/-- An operator close to an invertible one is invertible, with a doubled inverse bound. -/
theorem exists_equiv_of_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (J : E ≃L[ℝ] E) (N : E →L[ℝ] E) {l δ : ℝ}
    (hJ : ‖(J.symm : E →L[ℝ] E)‖ ≤ l) (hN : ‖N - (J : E →L[ℝ] E)‖ ≤ δ) (hlδ : l * δ ≤ 1 / 2) :
    ∃ e : E ≃L[ℝ] E, (e : E →L[ℝ] E) = N ∧ ‖(e.symm : E →L[ℝ] E)‖ ≤ 2 * l := by
  set M := (J.symm : E →L[ℝ] E) ∘L N
  have hM : ‖M - 1‖ ≤ 1 / 2 := by
    have : M - 1 = (J.symm : E →L[ℝ] E) ∘L (N - (J : E →L[ℝ] E)) := by
      ext v; simp [M]
    rw [this]
    calc _ ≤ ‖(J.symm : E →L[ℝ] E)‖ * ‖N - (J : E →L[ℝ] E)‖ := opNorm_comp_le _ _
      _ ≤ l * δ := mul_le_mul hJ hN (norm_nonneg _) (le_trans (norm_nonneg _) hJ)
      _ ≤ 1 / 2 := hlδ
  have h2 := norm_inverse_le_two hM
  obtain ⟨eM, heM⟩ := isInvertible_of_norm_sub_one_lt (lt_of_le_of_lt hM (by norm_num))
  have hNe : N = (J : E →L[ℝ] E) ∘L (eM : E →L[ℝ] E) := by
    rw [heM]; ext v; simp [M]
  refine ⟨eM.trans J, by rw [hNe]; rfl, ?_⟩
  have hs : ((eM.trans J).symm : E →L[ℝ] E) =
      (eM.symm : E →L[ℝ] E) ∘L (J.symm : E →L[ℝ] E) := rfl
  rw [hs]
  have h2' : ‖(eM.symm : E →L[ℝ] E)‖ ≤ 2 := by
    rw [← inverse_equiv, heM]; exact h2
  calc _ ≤ ‖(eM.symm : E →L[ℝ] E)‖ * ‖(J.symm : E →L[ℝ] E)‖ := opNorm_comp_le _ _
    _ ≤ 2 * l := mul_le_mul h2' hJ (norm_nonneg _) zero_le_two

theorem srcProj_srcIncl (a : Space n) : srcProj n p (srcIncl n p a) = a := by simp
theorem srcProj_unkIncl (b : Space p) : srcProj n p (unkIncl n p b) = 0 := by
  simp only [srcProj_apply, unkIncl_apply, sourceBlock_append]
theorem unkProj_srcIncl (a : Space n) : unkProj n p (srcIncl n p a) = 0 := by
  simp only [unkProj_apply, srcIncl_apply, unknownBlock_append]
theorem unkProj_unkIncl (b : Space p) : unkProj n p (unkIncl n p b) = b := by simp
theorem incl_proj (y : Space (n + p)) :
    srcIncl n p (srcProj n p y) + unkIncl n p (unkProj n p y) = y := by
  simp only [srcProj_apply, unkProj_apply]
  rw [← append_eq_add, append_blocks]

/-- The block triangular Jacobian of a graph map is invertible. -/
theorem exists_block_equiv (D : Space (n + p) →L[ℝ] Space p) (e : Space p ≃L[ℝ] Space p)
    (he : (e : Space p →L[ℝ] Space p) = D ∘L unkIncl n p) :
    ∃ L : Space (n + p) ≃L[ℝ] Space (n + p),
      (L : Space (n + p) →L[ℝ] Space (n + p)) =
        srcIncl n p ∘L srcProj n p + unkIncl n p ∘L D ∧
      ‖(L.symm : Space (n + p) →L[ℝ] Space (n + p))‖ ≤
        1 + ‖(e.symm : Space p →L[ℝ] Space p)‖ * (1 + ‖D‖) := by
  set A := srcIncl n p ∘L srcProj n p + unkIncl n p ∘L D
  set X : Space (n + p) →L[ℝ] Space p := (e.symm : Space p →L[ℝ] Space p) ∘L
    (unkProj n p - D ∘L srcIncl n p ∘L srcProj n p)
  set M := srcIncl n p ∘L srcProj n p + unkIncl n p ∘L X
  have hDe : ∀ c, D (unkIncl n p c) = e c := by
    intro c; rw [← ContinuousLinearEquiv.coe_coe, he]; rfl
  have hX : ∀ y, e (X y) = unkProj n p y - D (srcIncl n p (srcProj n p y)) := by
    intro y; simp [X]
  have h1 : ∀ y, A (M y) = y := by
    intro y
    have hs : srcProj n p (M y) = srcProj n p y := by
      simp only [M, add_apply, ContinuousLinearMap.comp_apply, map_add,
        srcProj_srcIncl, srcProj_unkIncl, add_zero]
    have hd : D (M y) = unkProj n p y := by
      simp only [M, add_apply, ContinuousLinearMap.comp_apply, map_add,
        hDe, hX]
      abel
    simp only [A, add_apply, ContinuousLinearMap.comp_apply, hs, hd]
    exact incl_proj y
  have h2 : ∀ w, M (A w) = w := by
    intro w
    have hs : srcProj n p (A w) = srcProj n p w := by
      simp only [A, add_apply, ContinuousLinearMap.comp_apply, map_add,
        srcProj_srcIncl, srcProj_unkIncl, add_zero]
    have hu : unkProj n p (A w) = D w := by
      simp only [A, add_apply, ContinuousLinearMap.comp_apply, map_add,
        unkProj_srcIncl, unkProj_unkIncl, zero_add]
    have hxw : X (A w) = unkProj n p w := by
      apply e.injective
      rw [hX, hu, hs]
      have : D w = D (srcIncl n p (srcProj n p w)) + D (unkIncl n p (unkProj n p w)) := by
        rw [← map_add, incl_proj]
      rw [this, hDe]; abel
    simp only [M, add_apply, ContinuousLinearMap.comp_apply, hs, hxw]
    exact incl_proj w
  refine ⟨ContinuousLinearEquiv.equivOfInverse A M h2 h1, rfl, ?_⟩
  show ‖M‖ ≤ _
  have h11 : ‖srcIncl n p ∘L srcProj n p‖ ≤ 1 := norm_srcIncl_comp_srcProj_le
  have hX' : ‖X‖ ≤ ‖(e.symm : Space p →L[ℝ] Space p)‖ * (1 + ‖D‖) := by
    refine (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (norm_sub_le _ _).trans (add_le_add norm_unkProj_le ?_)
    exact (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) h11)
  have h12 : ‖unkIncl n p ∘L X‖ ≤ ‖X‖ :=
    (opNorm_comp_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) norm_unkIncl_le)
  exact (norm_add_le _ _).trans (add_le_add h11 (h12.trans hX'))

/-- Explicit hypotheses for one regular root replay. -/
structure ReplayInput (n p K : ℕ) where
  x₀ : Space n
  root : Space n → Space p
  Φ : Space (n + p) → Space p
  Ψ : Space (n + p) → Space p
  domΦ : Set (Space (n + p))
  domΨ : Set (Space (n + p))
  domΦ_open : IsOpen domΦ
  domΨ_open : IsOpen domΨ
  Φ_analytic : AnalyticOnNhd ℝ Φ domΦ
  Ψ_analytic : AnalyticOnNhd ℝ Ψ domΨ
  Sx : ℝ
  Su : ℝ
  Sx_pos : 0 < Sx
  Su_pos : 0 < Su
  root_analytic : AnalyticOnNhd ℝ root (ball x₀ Sx)
  tubeΦ : rootTube x₀ root Sx Su ⊆ domΦ
  tubeΨ : rootTube x₀ root Sx Su ⊆ domΨ
  root_eq : ∀ x ∈ ball x₀ Sx, Φ (Fin.append x (root x)) = 0
  J : Space n → (Space p ≃L[ℝ] Space p)
  J_eq : ∀ x ∈ ball x₀ Sx,
    fderiv ℝ (fun v => Φ (Fin.append x v)) (root x) = (J x : Space p →L[ℝ] Space p)
  lJ : ℝ
  ΛΦ : ℝ
  ΛR : ℝ
  ε : ℝ
  lJ_ge : 1 ≤ lJ
  ΛΦ_ge : 1 ≤ ΛΦ
  ΛR_ge : 1 ≤ ΛR
  ε_pos : 0 < ε
  J_bound : ∀ x ∈ ball x₀ Sx, ‖((J x).symm : Space p →L[ℝ] Space p)‖ ≤ lJ
  Φ_bound : ∀ j, 1 ≤ j → j ≤ K → ∀ z ∈ rootTube x₀ root Sx Su,
    ‖iteratedFDeriv ℝ j Φ z‖ ≤ ΛΦ
  R_bound : ∀ j, 1 ≤ j → j ≤ K → ∀ x ∈ ball x₀ Sx, ‖iteratedFDeriv ℝ j root x‖ ≤ ΛR
  E_bound : ∀ j, j ≤ K → ∀ z ∈ rootTube x₀ root Sx Su,
    ‖iteratedFDeriv ℝ j (fun y => Ψ y - Φ y) z‖ ≤ ε

namespace ReplayInput

variable {K : ℕ} (I : ReplayInput n p K)

/-- The anchor of the graph. -/
def z₀ : Space (n + p) := Fin.append I.x₀ (I.root I.x₀)

/-- The graph map `(x, v) ↦ (x, Ψ(x, v))`. -/
def G (z : Space (n + p)) : Space (n + p) := Fin.append (sourceBlock z) (I.Ψ z)

theorem G_eq : I.G = fun z => srcIncl n p (srcProj n p z) + unkIncl n p (I.Ψ z) := by
  funext z; rw [G, append_eq_add]; rfl

theorem domΦΨ_open : IsOpen (I.domΦ ∩ I.domΨ) := I.domΦ_open.inter I.domΨ_open

theorem tube_sub : rootTube I.x₀ I.root I.Sx I.Su ⊆ I.domΦ ∩ I.domΨ :=
  fun z hz => ⟨I.tubeΦ hz, I.tubeΨ hz⟩

theorem root_contDiffOn (N : WithTop ℕ∞) : ContDiffOn ℝ N I.root (ball I.x₀ I.Sx) :=
  I.root_analytic.contDiffOn isOpen_ball.uniqueDiffOn

theorem Φ_contDiffOn (N : WithTop ℕ∞) : ContDiffOn ℝ N I.Φ I.domΦ :=
  I.Φ_analytic.contDiffOn I.domΦ_open.uniqueDiffOn

theorem Ψ_contDiffOn (N : WithTop ℕ∞) : ContDiffOn ℝ N I.Ψ I.domΨ :=
  I.Ψ_analytic.contDiffOn I.domΨ_open.uniqueDiffOn

theorem G_analyticAt {z : Space (n + p)} (hz : z ∈ I.domΨ) : AnalyticAt ℝ I.G z := by
  rw [G_eq]
  exact ((srcIncl n p).analyticAt _).comp ((srcProj n p).analyticAt z) |>.add
    (((unkIncl n p).analyticAt _).comp (I.Ψ_analytic z hz))

theorem G_contDiffOn (N : WithTop ℕ∞) : ContDiffOn ℝ N I.G I.domΨ := by
  rw [G_eq]
  exact ((srcIncl n p).contDiff.comp (srcProj n p).contDiff).contDiffOn.add
    ((unkIncl n p).contDiff.comp_contDiffOn (I.Ψ_contDiffOn N))

theorem norm_root_sub_le {x : Space n} (hx : x ∈ ball I.x₀ I.Sx) (hK : 1 ≤ K) :
    ‖I.root x - I.root I.x₀‖ ≤ I.ΛR * ‖x - I.x₀‖ := by
  have hdiff : ∀ y ∈ ball I.x₀ I.Sx, DifferentiableAt ℝ I.root y := fun y hy =>
    ((I.root_contDiffOn 1).differentiableOn (by norm_num) y hy).differentiableAt
      (isOpen_ball.mem_nhds hy)
  have hb : ∀ y ∈ ball I.x₀ I.Sx, ‖fderiv ℝ I.root y‖ ≤ I.ΛR := fun y hy => by
    rw [← norm_iteratedFDeriv_one]; exact I.R_bound 1 le_rfl hK y hy
  exact (convex_ball I.x₀ I.Sx).norm_image_sub_le_of_norm_fderiv_le hdiff hb
    (mem_ball_self I.Sx_pos) hx

/-- A sup-norm ball about the anchor of the graph lies in the tube. -/
theorem ball_sub_tube {ρ : ℝ} (hK : 1 ≤ K) (hρx : ρ ≤ I.Sx) (hρu : ρ * (1 + I.ΛR) ≤ I.Su) :
    ball I.z₀ ρ ⊆ rootTube I.x₀ I.root I.Sx I.Su := by
  intro z hz
  rw [mem_ball, dist_eq_norm] at hz
  have hz' : ‖z - Fin.append I.x₀ (I.root I.x₀)‖ < ρ := hz
  have hsx : ‖sourceBlock z - I.x₀‖ < ρ := by
    have := norm_sourceBlock_le (z - I.z₀)
    rw [sourceBlock_sub] at this
    simp only [z₀, sourceBlock_append] at this
    linarith [hz']
  have hsu : ‖unknownBlock z - I.root I.x₀‖ < ρ := by
    have := norm_unknownBlock_le (z - I.z₀)
    rw [unknownBlock_sub] at this
    simp only [z₀, unknownBlock_append] at this
    linarith [hz']
  have hxb : sourceBlock z ∈ ball I.x₀ I.Sx := by
    rw [mem_ball, dist_eq_norm]; linarith
  refine ⟨hxb, ?_⟩
  have hR := I.norm_root_sub_le hxb hK
  have hΛR := I.ΛR_ge
  calc ‖unknownBlock z - I.root (sourceBlock z)‖
      = ‖(unknownBlock z - I.root I.x₀) - (I.root (sourceBlock z) - I.root I.x₀)‖ := by
        congr 1; abel
    _ ≤ ‖unknownBlock z - I.root I.x₀‖ + ‖I.root (sourceBlock z) - I.root I.x₀‖ :=
        norm_sub_le _ _
    _ ≤ ρ + I.ΛR * ρ := by nlinarith [norm_nonneg (sourceBlock z - I.x₀)]
    _ = ρ * (1 + I.ΛR) := by ring
    _ ≤ I.Su := hρu

theorem x₀_mem : I.x₀ ∈ ball I.x₀ I.Sx := mem_ball_self I.Sx_pos

theorem z₀_mem_tube : I.z₀ ∈ rootTube I.x₀ I.root I.Sx I.Su :=
  append_mem_rootTube I.x₀_mem (by simp [I.Su_pos.le])

theorem hasFDerivAt_append_right (x : Space n) (v : Space p) :
    HasFDerivAt (fun v' : Space p => Fin.append x v') (unkIncl n p) v := by
  have h : (fun v' : Space p => Fin.append x v') = fun v' => unkIncl n p v' + srcIncl n p x := by
    funext v'; rw [append_eq_add]; exact add_comm _ _
  rw [h]; exact (unkIncl n p).hasFDerivAt.add_const _

theorem fderiv_partial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space (n + p) → F} {x : Space n} {v : Space p}
    (hf : DifferentiableAt ℝ f (Fin.append x v)) :
    fderiv ℝ (fun v' => f (Fin.append x v')) v = fderiv ℝ f (Fin.append x v) ∘L unkIncl n p :=
  (hf.hasFDerivAt.comp v (hasFDerivAt_append_right x v)).fderiv

theorem Φ_differentiableAt {z : Space (n + p)} (hz : z ∈ I.domΦ) :
    DifferentiableAt ℝ I.Φ z :=
  ((I.Φ_contDiffOn 1).contDiffAt (I.domΦ_open.mem_nhds hz)).differentiableAt (by simp)

theorem Ψ_differentiableAt {z : Space (n + p)} (hz : z ∈ I.domΨ) :
    DifferentiableAt ℝ I.Ψ z :=
  ((I.Ψ_contDiffOn 1).contDiffAt (I.domΨ_open.mem_nhds hz)).differentiableAt (by simp)

theorem fderiv_G {z : Space (n + p)} (hz : z ∈ I.domΨ) :
    fderiv ℝ I.G z = srcIncl n p ∘L srcProj n p + unkIncl n p ∘L fderiv ℝ I.Ψ z := by
  rw [G_eq]
  have h1 : HasFDerivAt (fun z => srcIncl n p (srcProj n p z)) (srcIncl n p ∘L srcProj n p) z :=
    (srcIncl n p ∘L srcProj n p).hasFDerivAt
  have h2 : HasFDerivAt (fun z => unkIncl n p (I.Ψ z)) (unkIncl n p ∘L fderiv ℝ I.Ψ z) z :=
    (unkIncl n p).hasFDerivAt.comp z (I.Ψ_differentiableAt hz).hasFDerivAt
  exact (h1.add h2).fderiv

theorem Ψ_bound {j : ℕ} (hj1 : 1 ≤ j) (hjK : j ≤ K) {z : Space (n + p)}
    (hz : z ∈ rootTube I.x₀ I.root I.Sx I.Su) :
    ‖iteratedFDeriv ℝ j I.Ψ z‖ ≤ I.ΛΦ + I.ε := by
  have hzΦ := I.tubeΦ hz
  have hzΨ := I.tubeΨ hz
  have hΦ : ContDiffAt ℝ j I.Φ z := (I.Φ_contDiffOn j).contDiffAt (I.domΦ_open.mem_nhds hzΦ)
  have hE : ContDiffAt ℝ j (fun y => I.Ψ y - I.Φ y) z :=
    ((I.Ψ_contDiffOn j).contDiffAt (I.domΨ_open.mem_nhds hzΨ)).sub hΦ
  have heq : I.Ψ = fun y => I.Φ y + (I.Ψ y - I.Φ y) := by funext y; abel
  rw [heq, fun_iteratedFDeriv_add_apply hΦ hE]
  exact (norm_add_le _ _).trans (add_le_add (I.Φ_bound j hj1 hjK z hz) (I.E_bound j hjK z hz))

/-- A bound for the forward derivatives of the graph map. -/
def ΛG : ℝ := 1 + I.ΛΦ + I.ε

/-- A bound for the inverse of the graph Jacobian at the anchor. -/
def lG : ℝ := 1 + 2 * I.lJ * (1 + I.ΛΦ + I.ε)

theorem one_le_ΛG : 1 ≤ I.ΛG := by
  have := I.ΛΦ_ge; have := I.ε_pos; unfold ΛG; linarith

theorem one_le_lG : 1 ≤ I.lG := by
  have := I.ΛΦ_ge; have := I.ε_pos; have := I.lJ_ge; unfold lG; nlinarith

theorem G_bound {j : ℕ} (hj1 : 1 ≤ j) (hjK : j ≤ K) {z : Space (n + p)}
    (hz : z ∈ rootTube I.x₀ I.root I.Sx I.Su) :
    ‖iteratedFDeriv ℝ j I.G z‖ ≤ I.ΛG := by
  have hzΨ := I.tubeΨ hz
  have h1 : ContDiffAt ℝ j (fun z => srcIncl n p (srcProj n p z)) z :=
    (srcIncl n p ∘L srcProj n p).contDiff.contDiffAt
  have hΨ : ContDiffAt ℝ j I.Ψ z := (I.Ψ_contDiffOn j).contDiffAt (I.domΨ_open.mem_nhds hzΨ)
  have h2 : ContDiffAt ℝ j (fun z => unkIncl n p (I.Ψ z)) z :=
    (unkIncl n p).contDiff.contDiffAt.comp z hΨ
  rw [G_eq, fun_iteratedFDeriv_add_apply h1 h2]
  have hA : ‖iteratedFDeriv ℝ j (fun z => srcIncl n p (srcProj n p z)) z‖ ≤ 1 := by
    have := norm_iteratedFDeriv_clm_le (srcIncl n p ∘L srcProj n p) z hj1
    exact this.trans norm_srcIncl_comp_srcProj_le
  have hB : ‖iteratedFDeriv ℝ j (fun z => unkIncl n p (I.Ψ z)) z‖ ≤ I.ΛΦ + I.ε := by
    have := (unkIncl n p).norm_iteratedFDeriv_comp_left hΨ le_rfl
    refine this.trans ?_
    have hb := I.Ψ_bound hj1 hjK hz
    nlinarith [norm_unkIncl_le (n := n) (p := p), norm_nonneg (unkIncl n p),
      norm_nonneg (iteratedFDeriv ℝ j I.Ψ z)]
  unfold ΛG
  linarith [norm_add_le (iteratedFDeriv ℝ j (fun z => srcIncl n p (srcProj n p z)) z)
    (iteratedFDeriv ℝ j (fun z => unkIncl n p (I.Ψ z)) z)]

/-- The Jacobian of the graph map at the anchor is invertible. -/
theorem exists_linearization (hK : 1 ≤ K) (hε : I.lJ * I.ε ≤ 1 / 2) :
    ∃ L : Space (n + p) ≃L[ℝ] Space (n + p),
      fderiv ℝ I.G I.z₀ = (L : Space (n + p) →L[ℝ] Space (n + p)) ∧
      ‖(L.symm : Space (n + p) →L[ℝ] Space (n + p))‖ ≤ I.lG := by
  have hz := I.z₀_mem_tube
  have hzΦ := I.tubeΦ hz
  have hzΨ := I.tubeΨ hz
  have hJ := I.J_eq I.x₀ I.x₀_mem
  rw [fderiv_partial (I.Φ_differentiableAt hzΦ)] at hJ
  set DvΨ := fderiv ℝ I.Ψ I.z₀ ∘L unkIncl n p
  have hnear : ‖DvΨ - ((I.J I.x₀ : Space p ≃L[ℝ] Space p) : Space p →L[ℝ] Space p)‖ ≤ I.ε := by
    rw [← hJ]
    have hsub : DvΨ - fderiv ℝ I.Φ (Fin.append I.x₀ (I.root I.x₀)) ∘L unkIncl n p =
        fderiv ℝ (fun y => I.Ψ y - I.Φ y) I.z₀ ∘L unkIncl n p := by
      have hE' : fderiv ℝ (fun y => I.Ψ y - I.Φ y) I.z₀ =
          fderiv ℝ I.Ψ I.z₀ - fderiv ℝ I.Φ I.z₀ :=
        ((I.Ψ_differentiableAt hzΨ).hasFDerivAt.sub (I.Φ_differentiableAt hzΦ).hasFDerivAt).fderiv
      rw [hE']
      ext v; simp [DvΨ, z₀]
    rw [hsub]
    refine (opNorm_comp_le _ _).trans ?_
    have h1 := I.E_bound 1 hK I.z₀ hz
    rw [norm_iteratedFDeriv_one] at h1
    nlinarith [norm_unkIncl_le (n := n) (p := p), norm_nonneg (unkIncl n p),
      norm_nonneg (fderiv ℝ (fun y => I.Ψ y - I.Φ y) I.z₀)]
  obtain ⟨e, he, hes⟩ := exists_equiv_of_near (I.J I.x₀) DvΨ (I.J_bound I.x₀ I.x₀_mem) hnear hε
  obtain ⟨L, hL, hLs⟩ := exists_block_equiv (fderiv ℝ I.Ψ I.z₀) e he
  refine ⟨L, by rw [I.fderiv_G hzΨ, hL], hLs.trans ?_⟩
  have hD : ‖fderiv ℝ I.Ψ I.z₀‖ ≤ I.ΛΦ + I.ε := by
    rw [← norm_iteratedFDeriv_one]; exact I.Ψ_bound le_rfl hK hz
  unfold lG
  have h0 := norm_nonneg ((e.symm : Space p →L[ℝ] Space p))
  have hm := mul_le_mul hes (show 1 + ‖fderiv ℝ I.Ψ I.z₀‖ ≤ 1 + I.ΛΦ + I.ε by linarith)
    (by positivity) (by linarith [I.lJ_ge])
  linarith

end ReplayInput

end Hilbert16.EliminationNumerics
