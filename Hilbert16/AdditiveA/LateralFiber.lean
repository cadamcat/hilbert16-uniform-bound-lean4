import Hilbert16.AdditiveA.FiberAssembly
import Hilbert16.AdditiveA.FiberParts
import Hilbert16.AdditiveA.LateralParts
import Hilbert16.AdditiveA.Pending.LateralDomainNorm
import Hilbert16.AdditiveA.Pending.LateralFieldAnalytic
import Hilbert16.AdditiveA.SmallEstimates
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAEquation
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAFieldValue
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALinearSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAStateSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-!
# The convergent lateral fiber change

Around the actual graph the fiber coefficients solve the triangular linear
recursion with diagonal `(m - 1) 𝔞`, with zero data at the vertex opposite to
the graph's. The zero-data inverse is bounded uniformly in `m` (on the vertex disk
after normalization by `e ^ ((m-1) A)`), so a majorant sequence of the coefficients
solves a majorant recursion whose partial sums stay bounded at a quarter of the field's
state radius; the series converges on one eighth of the state disk, is small there, and
satisfies the linearized equation.
Source: `06-additive.tex:236–245,356–364`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The fixed fraction of the profile room below which the fiber change exists. -/
def lateralFiberFraction (D : AdditiveARoomData) : ℝ :=
  1 / (2 ^ 24 * lateralProfileGrowth D.slow * (1 + |D.boundRatio|))

set_option maxHeartbeats 1000000 in
/-- Around any actual lateral graph, the convergent regular fiber change with
the exact linearized equation exists once the profile amplitudes are below a
fixed fraction of the field's profile room, depending only on the room data.
Source: `06-additive.tex:236–245,356–364`. -/
theorem exists_lateral_fiber : ∃ c : AdditiveARoomData → ℝ, (∀ D, 0 < c D) ∧
    ∀ (S : AdditiveASpec) (G : AdditiveLateralGeometry) (profileRadius parameterRadius : ℝ),
      StandardGeometry G → 0 < profileRadius →
      profileRadius ≤ c (additiveARoomData S) * min 1 S.profileRadius →
      0 < parameterRadius → parameterRadius < S.parameterRadius →
      ∀ Γ : LateralGraph S G profileRadius parameterRadius (S.stateRadius / 8),
      Nonempty (LateralFiber S G profileRadius parameterRadius (S.stateRadius / 8) Γ.graph) := by
  refine ⟨lateralFiberFraction, fun D => ?_, ?_⟩
  · have := one_le_lateralProfileGrowth D.slow
    unfold lateralFiberFraction
    positivity
  intro S G ρ η hG hρ hρc hη hηS Γ
  set g := lateralProfileGrowth S.slow with hgdef
  have hg : 1 ≤ g := one_le_lateralProfileGrowth S.slow
  have hρS := S.profileRadius_positive
  have hrS := S.stateRadius_positive
  have hbound := S.field.bound_positive
  set b : ℝ := S.field.bound / S.stateRadius with hbdef
  have hbpos : 0 < b := div_pos hbound hrS
  set κ : ℝ := 1 / (2 ^ 24 * (1 + |b|)) with hκdef
  have hκpos : 0 < κ := by positivity
  have hκsmall : κ ≤ 1 / 2 ^ 24 := by
    rw [hκdef]
    apply one_div_le_one_div_of_le (by positivity)
    have : 0 ≤ |b| := abs_nonneg b
    nlinarith
  have hbκ : b * κ ≤ 1 / 2 ^ 24 := by
    rw [hκdef, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : b ≤ |b| := le_abs_self b
    nlinarith
  have hc : lateralFiberFraction (additiveARoomData S) * g = κ := by
    unfold lateralFiberFraction additiveARoomData
    simp only [hκdef, hbdef, hgdef]
    have hg0 : lateralProfileGrowth S.slow ≠ 0 := by linarith
    field_simp
  have hmin1 : min 1 S.profileRadius ≤ 1 := min_le_left _ _
  have hmin2 : min 1 S.profileRadius ≤ S.profileRadius := min_le_right _ _
  have hcnn : 0 ≤ lateralFiberFraction (additiveARoomData S) := by
    unfold lateralFiberFraction; positivity
  have hu1 : ρ * g ≤ κ := by
    calc ρ * g ≤ lateralFiberFraction (additiveARoomData S) * min 1 S.profileRadius * g := by
          gcongr
      _ ≤ lateralFiberFraction (additiveARoomData S) * 1 * g := by gcongr
      _ = κ := by rw [mul_one, hc]
  have hu2 : ρ * g ≤ κ * S.profileRadius := by
    calc ρ * g ≤ lateralFiberFraction (additiveARoomData S) * min 1 S.profileRadius * g := by
          gcongr
      _ ≤ lateralFiberFraction (additiveARoomData S) * S.profileRadius * g := by gcongr
      _ = κ * S.profileRadius := by rw [← hc]; ring
  have hu0 : 0 < ρ * g := by positivity
  have hu14 : ρ * g < 1 / 4 := by
    have : (1 : ℝ) / 2 ^ 24 < 1 / 4 := by norm_num
    linarith
  have h2u : 2 * (ρ * g) < S.profileRadius := by
    have : κ * S.profileRadius ≤ S.profileRadius / 2 ^ 24 := by
      calc κ * S.profileRadius ≤ 1 / 2 ^ 24 * S.profileRadius := by gcongr
        _ = S.profileRadius / 2 ^ 24 := by ring
    have : S.profileRadius / 2 ^ 24 < S.profileRadius / 2 := by
      apply div_lt_div_of_pos_left hρS (by norm_num) (by norm_num)
    linarith
  obtain ⟨hfield, hest⟩ := lateral_small_estimates S G hG ρ η hρ hηS h2u hu14
  set B₀ : ℝ := S.field.bound * (2 * (ρ * g)) / S.profileRadius with hB₀
  set L₀ : ℝ := 2 * S.field.bound * (2 * (ρ * g)) / (S.profileRadius * S.stateRadius) with hL₀
  have hratio : ρ * g / S.profileRadius ≤ κ := by rw [div_le_iff₀ hρS]; exact hu2
  have hL₀b : L₀ ≤ 4 / 2 ^ 24 := by
    have : L₀ = 4 * b * (ρ * g / S.profileRadius) := by
      rw [hL₀, hbdef]; field_simp; ring
    rw [this]
    calc 4 * b * (ρ * g / S.profileRadius) ≤ 4 * b * κ := by gcongr
      _ = 4 * (b * κ) := by ring
      _ ≤ 4 * (1 / 2 ^ 24) := by gcongr
      _ = 4 / 2 ^ 24 := by ring
  have hB₀b : B₀ ≤ 2 * S.stateRadius / 2 ^ 24 := by
    have : B₀ = 2 * (b * S.stateRadius) * (ρ * g / S.profileRadius) := by
      rw [hB₀, hbdef]; field_simp
    rw [this]
    calc 2 * (b * S.stateRadius) * (ρ * g / S.profileRadius)
        ≤ 2 * (b * S.stateRadius) * κ := by gcongr
      _ = 2 * S.stateRadius * (b * κ) := by ring
      _ ≤ 2 * S.stateRadius * (1 / 2 ^ 24) := by gcongr
      _ = 2 * S.stateRadius / 2 ^ 24 := by ring
  have hL₀nn : 0 ≤ L₀ := by positivity
  have hB₀nn : 0 ≤ B₀ := by positivity
  -- the fiber change on each polygon
  have hslice : ∀ upper q R, G.threshold < q → 4 * q < R →
      Nonempty (FiberSlice S G ρ η upper q R (Γ.graph upper q R)) := by
    intro upper q R hq hR
    set U := additiveAParameterDomain G S ρ η upper q R with hUdef
    set gr := Γ.graph upper q R with hgr
    have hq1 : 1 < q := G.threshold_large.trans hq
    have hwpos : ∀ x ∈ U, 0 < ‖x.2.1‖ := fun x hx =>
      (by positivity : (0 : ℝ) < q / 256).trans
        (lateral_domain_norm G hG upper q R hq hR x.2.1 hx.2.1)
    have hwinv : ∀ x ∈ U, ‖x.2.1‖⁻¹ ≤ 256 := by
      intro x hx
      have h1 := lateral_domain_norm G hG upper q R hq hR x.2.1 hx.2.1
      rw [inv_le_comm₀ (hwpos x hx) (by norm_num)]
      linarith
    have hgs : ∀ x ∈ U, ‖gr x‖ ≤ S.stateRadius / 128 := by
      intro x hx
      have := Γ.graph_small upper q R x hq hR hx
      linarith
    obtain ⟨-, -, -, -, hfan⟩ := lateral_field_analytic S G ρ η upper q R hq hR hfield
    have hgdiff : ∀ x ∈ U, HasDerivAt (fun v => additiveAFieldValue G S upper q R x v)
        (additiveAStateSlope G S upper q R x (gr x)) (gr x) := by
      intro x hx
      have hmem : ((x, gr x) : AdditiveLateralPoint S × ℂ) ∈
          {y : AdditiveLateralPoint S × ℂ | y.1 ∈ U ∧ ‖y.2‖ < S.stateRadius} :=
        ⟨hx, (hgs x hx).trans_lt (by linarith)⟩
      have han : AnalyticAt ℂ (fun v => additiveAFieldValue G S upper q R x v) (gr x) :=
        AnalyticAt.comp (g := fun y : AdditiveLateralPoint S × ℂ =>
          additiveAFieldValue G S upper q R y.1 y.2) (f := fun v => (x, v))
          (hfan _ hmem) (analyticAt_const.prod analyticAt_id)
      exact han.differentiableAt.hasDerivAt
    have hderivb : ∀ x ∈ U, ‖additiveAStateSlope G S upper q R x (gr x)‖ ≤ L₀ := by
      intro x hx
      refine norm_deriv_le_of_lip' hL₀nn ?_
      have hball : Metric.ball (gr x) (S.stateRadius / 4) ∈ nhds (gr x) :=
        Metric.ball_mem_nhds _ (by positivity)
      filter_upwards [hball] with v hv
      have hv' : ‖v‖ ≤ S.stateRadius / 2 := by
        have h1 : ‖v - gr x‖ < S.stateRadius / 4 := by rwa [Metric.mem_ball, dist_eq_norm] at hv
        have h2 := hgs x hx
        calc ‖v‖ = ‖(v - gr x) + gr x‖ := by ring_nf
          _ ≤ ‖v - gr x‖ + ‖gr x‖ := norm_add_le _ _
          _ ≤ S.stateRadius / 2 := by linarith
      exact ((hest upper q R hq hR x hx).2 v (gr x) hv'
        ((hgs x hx).trans (by linarith))).2
    have hσn : ‖(S.sign : ℂ)‖ = 1 := by rcases S.sign_choice with h | h <;> simp [h]
    have hslope : ∀ x ∈ U, ‖additiveALinearSlope G S upper q R x (gr x) - S.sign‖ ≤ 1 / 64 := by
      intro x hx
      have hZ : ‖lateralSlowProfiles G S.slow upper q R x (Fin.last S.slow.count)‖ ≤
          2 * (ρ * g) :=
        (norm_le_pi_norm _ _).trans (hest upper q R hq hR x hx).1
      have heq : additiveALinearSlope G S upper q R x (gr x) - S.sign =
          (S.sign : ℂ) * lateralSlowProfiles G S.slow upper q R x (Fin.last S.slow.count) +
            additiveAStateSlope G S upper q R x (gr x) * (x.2.1)⁻¹ := by
        simp only [additiveALinearSlope]; ring
      rw [heq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, hσn, one_mul, norm_inv]
      have h1 := mul_le_mul (hderivb x hx) (hwinv x hx) (inv_nonneg.mpr (norm_nonneg _)) hL₀nn
      have : (2 : ℝ) * (ρ * g) + L₀ * 256 ≤ 1 / 64 := by
        have h3 : (2 : ℝ) * (1 / 2 ^ 24) + 4 / 2 ^ 24 * 256 ≤ 1 / 64 := by norm_num
        nlinarith
      linarith
    have hrem : ∀ x ∈ U, ∀ y ∈ Metric.ball (0 : ℂ) (9 * S.stateRadius / 20),
        ‖fiberRemainder S G upper q R gr x y‖ ≤ S.stateRadius / 1200 := by
      intro x hx y hy
      have hy' : ‖y‖ < 9 * S.stateRadius / 20 := mem_ball_zero_iff.mp hy
      have hgy : ‖gr x + y‖ ≤ S.stateRadius / 2 := by
        have := hgs x hx
        calc ‖gr x + y‖ ≤ ‖gr x‖ + ‖y‖ := norm_add_le _ _
          _ ≤ S.stateRadius / 2 := by linarith
      have hg2 : ‖gr x‖ ≤ S.stateRadius / 2 := (hgs x hx).trans (by linarith)
      have h1 := ((hest upper q R hq hR x hx).2 (gr x + y) (gr x) hgy hg2).1
      have h2 := ((hest upper q R hq hR x hx).2 (gr x) (gr x) hg2 hg2).1
      unfold fiberRemainder
      rw [div_eq_mul_inv, norm_mul, norm_inv]
      have hnum : ‖additiveAFieldValue G S upper q R x (gr x + y) -
          additiveAFieldValue G S upper q R x (gr x) -
          additiveAStateSlope G S upper q R x (gr x) * y‖ ≤ 2 * B₀ + L₀ * (9 * S.stateRadius / 20) := by
        refine (norm_sub_le _ _).trans ?_
        refine add_le_add ((norm_sub_le _ _).trans (by linarith)) ?_
        rw [norm_mul]
        exact mul_le_mul (hderivb x hx) hy'.le (norm_nonneg _) hL₀nn
      calc _ ≤ (2 * B₀ + L₀ * (9 * S.stateRadius / 20)) * 256 :=
            mul_le_mul hnum (hwinv x hx) (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
        _ ≤ S.stateRadius / 1200 := by
            have h3 : (2 * (2 * S.stateRadius / 2 ^ 24) +
                4 / 2 ^ 24 * (9 * S.stateRadius / 20)) * 256 ≤ S.stateRadius / 1200 := by
              nlinarith
            have h4 : (2 * B₀ + L₀ * (9 * S.stateRadius / 20)) ≤
                (2 * (2 * S.stateRadius / 2 ^ 24) + 4 / 2 ^ 24 * (9 * S.stateRadius / 20)) := by
              have : L₀ * (9 * S.stateRadius / 20) ≤ 4 / 2 ^ 24 * (9 * S.stateRadius / 20) :=
                mul_le_mul_of_nonneg_right hL₀b (by positivity)
              linarith
            nlinarith
    have hE : ∀ x ∈ U, ‖additiveAEquation G S upper q R x (gr x)‖ ≤
        2 * (S.stateRadius / 128) + 256 * B₀ := by
      intro x hx
      have hZ : ‖lateralSlowProfiles G S.slow upper q R x (Fin.last S.slow.count)‖ ≤
          2 * (ρ * g) :=
        (norm_le_pi_norm _ _).trans (hest upper q R hq hR x hx).1
      have hg2 : ‖gr x‖ ≤ S.stateRadius / 2 := (hgs x hx).trans (by linarith)
      have hf := ((hest upper q R hq hR x hx).2 (gr x) (gr x) hg2 hg2).1
      unfold additiveAEquation
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_mul, hσn, one_mul]
        have h1 : ‖1 + lateralSlowProfiles G S.slow upper q R x (Fin.last S.slow.count)‖ ≤ 2 := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_one]; linarith
        exact mul_le_mul h1 (hgs x hx) (norm_nonneg _) (by norm_num)
      · rw [div_eq_mul_inv, norm_mul, norm_inv, mul_comm]
        exact mul_le_mul (hwinv x hx) hf (norm_nonneg _) (by norm_num)
    exact lateral_fiber_slice S G hG ρ η upper q R hq hR hfield
      (Γ.graph_analytic upper q R hq hR) hgs (fun x hx => Γ.graph_equation upper q R x hq hR hx)
      hE hslope hrem hgdiff
  -- assemble the record
  classical
  let sl : ∀ upper q R, G.threshold < q → 4 * q < R →
      FiberSlice S G ρ η upper q R (Γ.graph upper q R) :=
    fun upper q R hq hR => Classical.choice (hslice upper q R hq hR)
  let tr : Bool → ℝ → ℝ → AdditiveLateralPoint S → ℂ → ℂ := fun upper q R =>
    if h : G.threshold < q ∧ 4 * q < R then (sl upper q R h.1 h.2).transform else fun _ _ => 0
  let co : Bool → ℝ → ℝ → AdditiveLateralPoint S → ℕ → ℂ := fun upper q R =>
    if h : G.threshold < q ∧ 4 * q < R then (sl upper q R h.1 h.2).coefficient else
      fun x m => if m = 0 then Γ.graph upper q R x else if m = 1 then 1 else 0
  have htr : ∀ upper q R (hq : G.threshold < q) (hR : 4 * q < R),
      tr upper q R = (sl upper q R hq hR).transform := by
    intro upper q R hq hR; simp only [tr, dif_pos (And.intro hq hR)]
  have hco : ∀ upper q R (hq : G.threshold < q) (hR : 4 * q < R),
      co upper q R = (sl upper q R hq hR).coefficient := by
    intro upper q R hq hR; simp only [co, dif_pos (And.intro hq hR)]
  obtain ⟨hμnn, -, hμsum, hμtail⟩ := lateralFiberMajorant_facts hrS
  have hcmpM : ∀ m, lateralFiberMajorant S.stateRadius (m + 2) * (S.stateRadius / 8) ^ (m + 2) ≤
      fiberMajorant 15 (S.stateRadius / 1200) (15 / 14 * (20 / (9 * S.stateRadius))) (m + 2) *
        (S.stateRadius / 4) ^ (m + 2) := by
    intro m
    unfold lateralFiberMajorant
    have h1 := hμnn (m + 2)
    have h2 : (15 / 14 : ℝ) ^ (m + 2 - 1) * (S.stateRadius / 8) ^ (m + 2) ≤
        (S.stateRadius / 4) ^ (m + 2) := by
      have h3 : (15 / 14 : ℝ) ^ (m + 2 - 1) ≤ 2 ^ (m + 2) :=
        (pow_le_pow_left₀ (by norm_num) (by norm_num : (15 / 14 : ℝ) ≤ 2) _).trans
          (pow_le_pow_right₀ (by norm_num) (by omega))
      calc (15 / 14 : ℝ) ^ (m + 2 - 1) * (S.stateRadius / 8) ^ (m + 2)
          ≤ 2 ^ (m + 2) * (S.stateRadius / 8) ^ (m + 2) := by gcongr
        _ = (S.stateRadius / 4) ^ (m + 2) := by
            rw [← mul_pow]; congr 1; ring
    nlinarith
  have hMnn : ∀ m, 0 ≤ lateralFiberMajorant S.stateRadius m := fun m => by
    unfold lateralFiberMajorant; have := hμnn m; positivity
  have hMsum : Summable (fun m => lateralFiberMajorant S.stateRadius (m + 2) *
      (S.stateRadius / 8) ^ (m + 2)) :=
    Summable.of_nonneg_of_le (fun m => by have := hMnn (m + 2); positivity) hcmpM hμsum
  refine ⟨⟨tr, co, ?_, ?_, ?_, ?_, ?_, ?_, lateralFiberMajorant S.stateRadius, hMnn, ?_, hMsum,
    ?_, ?_, ?_, ?_⟩⟩
  · intro upper q R hq hR
    rw [htr upper q R hq hR]; exact (sl upper q R hq hR).transform_analytic
  · intro upper q R m hq hR
    rw [hco upper q R hq hR]; exact (sl upper q R hq hR).coefficient_analytic m
  · intro upper q R x
    by_cases h : G.threshold < q ∧ 4 * q < R
    · rw [hco upper q R h.1 h.2]; exact (sl upper q R h.1 h.2).zero_coefficient x
    · simp only [co, dif_neg h, if_true]
  · intro upper q R x
    by_cases h : G.threshold < q ∧ 4 * q < R
    · rw [hco upper q R h.1 h.2]; exact (sl upper q R h.1 h.2).linear_coefficient x
    · simp only [co, dif_neg h]; simp
  · intro upper q R x m hq hR hx
    rw [hco upper q R hq hR, htr upper q R hq hR]
    exact (sl upper q R hq hR).taylor_coefficient x m hx
  · intro upper q R x u hq hR hx hu
    rw [hco upper q R hq hR, htr upper q R hq hR]
    exact (sl upper q R hq hR).converges x u hx hu
  · intro upper q R x m hq hR hx hm
    rw [hco upper q R hq hR]
    exact (sl upper q R hq hR).majorizes x m hx hm
  · calc (∑' m, lateralFiberMajorant S.stateRadius (m + 2) * (S.stateRadius / 8) ^ (m + 2))
        ≤ ∑' m, fiberMajorant 15 (S.stateRadius / 1200) (15 / 14 * (20 / (9 * S.stateRadius)))
            (m + 2) * (S.stateRadius / 4) ^ (m + 2) := hMsum.tsum_le_tsum hcmpM hμsum
      _ ≤ S.stateRadius / 32 := hμtail
      _ = S.stateRadius / 8 / 4 := by ring
  · intro upper q R x u hq hR hx hu
    rw [htr upper q R hq hR]
    exact (sl upper q R hq hR).regular x u hx hu
  · intro upper q R z a m hq hR hz ha hm
    rw [hco upper q R hq hR]
    exact (sl upper q R hq hR).fiber_boundary z a m hz ha hm
  · intro upper q R x u hq hR hx hu
    rw [htr upper q R hq hR]
    exact (sl upper q R hq hR).linearization x u hx hu

end Hilbert16.AdditiveA
