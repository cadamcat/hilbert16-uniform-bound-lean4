import Hilbert16.AdditiveA.FormalGraph
import Hilbert16.AdditiveA.FormalGraphGevrey
import Hilbert16.AdditiveA.FormalLateral
import Hilbert16.AdditiveA.FormalTransform
import Hilbert16.AdditiveA.FormalTransformGevrey
import Hilbert16.AdditiveA.FormalTransformResidual
import Hilbert16.AdditiveA.LateralGraphRemainder
import Hilbert16.AdditiveA.LateralSlopeRemainder
import Hilbert16.AdditiveA.Pending.FiberNumeric
import Hilbert16.AdditiveA.Pending.FieldSecondDifference
import Hilbert16.AdditiveA.Pending.FormalCurveDeriv
import Hilbert16.AdditiveA.Pending.FormalGraphAnalytic
import Hilbert16.AdditiveA.Pending.FormalPartialDeriv
import Hilbert16.AdditiveA.Pending.FormalTransformAnalytic
import Hilbert16.AdditiveA.Pending.FormalTransformZero
import Hilbert16.AdditiveA.Pending.GevreyAbsorb
import Hilbert16.AdditiveA.Pending.LateralFormalRoom
import Hilbert16.AdditiveA.Pending.NeighborField
import Hilbert16.AdditiveA.Pending.PlainGronwall
import Hilbert16.AdditiveA.Pending.PolygonPrimitive
import Hilbert16.AdditiveA.Pending.ResidualBound
import Hilbert16.AdditiveA.Pending.SchwarzOrder
import Hilbert16.AdditiveA.Pending.SegmentRe
import Hilbert16.AdditiveA.Pending.SlopeAnalytic
import Hilbert16.AdditiveA.Pending.TransformCurve
import Hilbert16.AdditiveA.Pending.TransformQuadratic
import Hilbert16.AdditiveA.Pending.TransformResidualBound
import Hilbert16.AdditiveA.Pending.TransformResidualOrder
import Hilbert16.AdditiveA.Pending.TransformTruncQuadratic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAEquation
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAFieldValue
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALinearSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveASlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAStateSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.TransformZero
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowPartial
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.LateralFormalArguments
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Optimal truncation error of the actual fiber change

Fix a padded lateral point `w` and a fiber coordinate `u₀`. The linearized
characteristic `c (ζ) = u₀ exp (Λ ζ - Λ w)`, `Λ' = λ`, shrinks along the
horizontal segment of length `(p/4) |w|` ending at `w` from the side opposite
to the graph's vertex. Along it, `Y = T (ζ, c)` and the graph solve the lateral
equation, and the formal fiber truncation along the same characteristic solves
it up to the formal residual and the slope error. The difference `E` of the
fiber parts, divided by `c`, has no linear growth; its forcing is controlled by
the graph and slope errors and by the residual, which vanishes at `u = 0`. At
the start `E / c = O (c)` is exponentially small. The truncation of order
`J + 1` is used along the segment, so that the residual integrates to the
optimal size; the last formal term is then subtracted.
Source: `06-additive.tex:562–664`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

set_option maxHeartbeats 40000000 in
/-- Optimal truncation error of the fiber part of the actual fiber change at
padded lateral points, for fiber coordinates in a fixed disk.
Source: `06-additive.tex:562–664`. -/
theorem lateral_fiber_remainder {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    {ε p : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 8) (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∀ (upper : Bool) (q R : ℝ) (x : AdditiveLateralPoint S) (J : ℕ) (u : ℂ),
      L.geometry.threshold < q → 4 * q < R → x ∈ lateralCore L ε p upper q R → 1 ≤ J →
      (J : ℝ) ≤ c * ‖x.2.1‖ → ‖u‖ ≤ L.stateRadius / 8 →
      ‖(L.transform upper q R x u - L.graph upper q R x) -
          (formalTransformPartial S J (lateralFormalArguments L.geometry S upper q R x) u
              (Complex.exp (-L.geometry.logarithm upper q R x.2.1)) -
            formalTransformPartial S J (lateralFormalArguments L.geometry S upper q R x) 0
              (Complex.exp (-L.geometry.logarithm upper q R x.2.1)))‖ ≤
        ‖u‖ * (K ^ (J + 1) * (J.factorial : ℝ) * ‖x.2.1‖ ^ (-(J : ℝ))) := by
  classical
  set G := L.geometry with hG
  set ρ₀ := min S.profileRadius (1 / 2) with hρ₀def
  set η₀ := S.parameterRadius with hη₀def
  have hSρ := S.profileRadius_positive
  have hρ₀ : 0 < ρ₀ := lt_min hSρ (by norm_num)
  have hρS : ρ₀ ≤ S.profileRadius := min_le_left _ _
  have hρ1 : ρ₀ ≤ 1 / 2 := min_le_right _ _
  have hη₀ : 0 < η₀ := S.parameterRadius_positive
  have hSr : 0 < S.stateRadius := S.stateRadius_positive
  set r₀ := S.stateRadius / 8 with hr₀def
  have hr₀ : 0 < r₀ := by positivity
  obtain ⟨MT, cT, hMT, hcT, hTres⟩ :=
    formal_transform_residual_bound S hρ₀ hρS hρ1 hη₀ le_rfl hr₀ le_rfl
  obtain ⟨M2, c2, hM2, hc2, hquad⟩ :=
    formal_transform_trunc_quadratic S hρ₀ hρS hρ1 hη₀ le_rfl hr₀ le_rfl
  obtain ⟨KT, hKT, hTgev⟩ := formal_transform_gevrey S hρ₀ hρS hρ1 hη₀ le_rfl hr₀ le_rfl
  have hTan := formal_transform_analytic S hρ₀ hρS hρ1 hη₀ le_rfl
  obtain ⟨hUopen, hgan⟩ := formal_graph_analytic S hρ₀ hρS hρ1 hη₀ le_rfl
  obtain ⟨Mg, cgr, hMg, hcgr, hgres⟩ := formal_graph_residual_bound S hρ₀ hρS hρ1 hη₀ le_rfl
  have hp4 : 0 < p / 4 := by positivity
  obtain ⟨Kg, cg, hKg, hcg, hgraph⟩ :=
    lateral_graph_remainder L hε0 (by linarith) hp4 (by linarith)
  obtain ⟨Ks, cs, hKs, hcs, hslope⟩ :=
    lateral_slope_remainder L hε0 (by linarith) hp4 (by linarith)
  obtain ⟨ca, Ka, hca, hKa, habs⟩ := exp_le_gevrey_of_le (b := p / 8) (by positivity)
  set B := S.field.bound with hBdef
  have hB : 0 < B := S.field.bound_positive
  set CN := 16 * B / S.stateRadius ^ 2 with hCNdef
  have hCN : 0 ≤ CN := by positivity
  have hrL := L.stateRadius_positive
  have hrLS := L.stateRadius_small
  set r₁ := L.stateRadius / 8 with hr₁def
  have hr₁ : 0 < r₁ := by positivity
  have hr₁a : r₁ ≤ r₀ / 4 := by rw [hr₁def, hr₀def]; linarith
  have hr₁b : r₁ ≤ L.stateRadius / 2 := by rw [hr₁def]; linarith
  set c := min (min (min (cg / 4) (cs / 4)) (min (cT / 4) (cgr / 4)))
    (min (min ca (1 / 2)) (min (S.stateRadius / (16 * B)) (min (c2 / 4) (1 / (2 * M2 * r₁ + 1)))))
    with hcdef
  have hc : 0 < c := lt_min (lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (by positivity))) (lt_min (lt_min hca (by norm_num))
      (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  have hcg' : c ≤ cg / 4 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hcs' : c ≤ cs / 4 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hcT' : c ≤ cT / 4 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hcgr' : c ≤ cgr / 4 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hca' : c ≤ ca := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hchalf : c ≤ 1 / 2 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hcB : c ≤ S.stateRadius / (16 * B) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hc2' : c ≤ c2 / 4 :=
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hcM2 : c ≤ 1 / (2 * M2 * r₁ + 1) :=
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  -- the final constant
  set Q := 4 * (Kg + Ks + Ka + KT + 2 * Real.exp 1 / cT + 1) with hQdef
  have heT : 0 ≤ 2 * Real.exp 1 / cT := by positivity
  have hQKT : KT ≤ Q := by rw [hQdef]; linarith
  set Γ := Real.exp (CN * r₁) with hΓdef
  set A₀ := (1 / (4 * L.stateRadius) + M2) * r₁ with hA₀def
  set Acoef := Γ * (A₀ + 2 * (CN + 1) * (Kg + 1) * (Ks + 1) + MT + 1) + 8 / r₀ with hAcoefdef
  have hA0 : 0 ≤ A₀ := by positivity
  have hAcoef : 0 ≤ Acoef := by positivity
  set K := (1 + Acoef) * Q with hKdef
  refine ⟨K, c, by positivity, hc, ?_⟩
  intro upper q R x J u hq hR hx hJ hJc hu
  have hx' := hx
  obtain ⟨hz, hwU, hball, ha⟩ := hx
  set z := x.1 with hzdef
  set w := x.2.1 with hwdef
  set a := x.2.2 with hadef
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hwpos : 0 < ‖w‖ := by
    by_contra h
    push_neg at h
    have : c * ‖w‖ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le h
    linarith
  have hwdom : w ∈ G.domain upper q R := Set.mem_union_left _ (Set.mem_union_left _ hwU)
  obtain ⟨hxdom, hXroom⟩ := lateral_formal_room L hε0 (by linarith) hq hR (x := x) hz hwdom ha
  have hgev0 : ∀ v : ℂ, ‖v‖ ≤ 0 → v = 0 := fun v hv => norm_le_zero_iff.mp hv
  -- the case `u = 0`
  by_cases hu0 : u = 0
  · subst hu0
    rw [L.transform_zero upper q R x hq hR hxdom]
    simp
  have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  set σ : ℝ := S.sign with hσdef
  have hσ : σ = -1 ∨ σ = 1 := S.sign_choice
  have hσ2 : (σ : ℂ) * σ = 1 := by rcases hσ with h | h <;> simp [h]
  have hσn : ‖(σ : ℂ)‖ = 1 := by rcases hσ with h | h <;> simp [h]
  set U := additivePolygon G.factor G.slope G.obstacle G.tilt q R upper with hUdef
  have hq1 : 1 < q := lt_trans G.threshold_large hq
  have hq0 : 0 < q := by linarith
  -- size of the lateral variable
  have hwbig : 16 * B / S.stateRadius ≤ ‖w‖ := by
    have h1 : 1 ≤ c * ‖w‖ := hJ1.trans hJc
    have h2 : c * ‖w‖ ≤ S.stateRadius / (16 * B) * ‖w‖ := mul_le_mul_of_nonneg_right hcB hwpos.le
    have h3 : 1 ≤ S.stateRadius / (16 * B) * ‖w‖ := h1.trans h2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h3
    rw [div_le_iff₀ hSr]; linarith
  have hJw : (J : ℝ) + 1 ≤ 2 * c * ‖w‖ := by linarith
  have hwM2 : 2 * M2 * r₁ + 1 ≤ ‖w‖ := by
    have h1 : 1 ≤ c * ‖w‖ := hJ1.trans hJc
    have h2 : c * ‖w‖ ≤ 1 / (2 * M2 * r₁ + 1) * ‖w‖ := mul_le_mul_of_nonneg_right hcM2 hwpos.le
    have h3 := h1.trans h2
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity), one_mul] at h3
    exact h3
  have hJw1 : (J : ℝ) + 1 ≤ ‖w‖ := by
    have : 2 * c * ‖w‖ ≤ ‖w‖ := by nlinarith
    linarith
  -- the segment, coming from the side opposite to the graph vertex
  set Ls := p / 4 * ‖w‖ with hLsdef
  have hLs : 0 < Ls := by positivity
  have hLsw : Ls ≤ ‖w‖ / 8 := by rw [hLsdef]; nlinarith
  set ζ : ℝ → ℂ := fun t => w + (σ : ℂ) * ((t - Ls : ℝ) : ℂ) with hζdef
  have hζdist : ∀ t ∈ Icc (0 : ℝ) Ls, ‖ζ t - w‖ ≤ Ls := by
    intro t ht
    simp only [hζdef, add_sub_cancel_left, norm_mul, hσn, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.1]
  have hζnorm : ∀ t ∈ Icc (0 : ℝ) Ls, ‖w‖ / 2 ≤ ‖ζ t‖ ∧ ‖ζ t‖ ≤ 2 * ‖w‖ := by
    intro t ht
    have h := norm_sub_norm_le w (w - ζ t)
    rw [sub_sub_cancel] at h
    have h2 : ‖w - ζ t‖ ≤ Ls := by rw [norm_sub_rev]; exact hζdist t ht
    constructor
    · linarith
    · have : ‖ζ t‖ ≤ ‖w‖ + ‖ζ t - w‖ := by
        have := norm_add_le w (ζ t - w); rwa [add_sub_cancel] at this
      linarith [hζdist t ht]
  have hζball : ∀ t ∈ Icc (0 : ℝ) Ls, Metric.ball (ζ t) (p / 4 * ‖ζ t‖) ⊆
      Metric.ball w (p * ‖w‖) := by
    intro t ht ξ hξ
    rw [mem_ball, dist_eq_norm] at hξ ⊢
    have h1 := hζdist t ht
    have h2 := (hζnorm t ht).2
    calc ‖ξ - w‖ ≤ ‖ξ - ζ t‖ + ‖ζ t - w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < p / 4 * ‖ζ t‖ + Ls := by linarith
      _ ≤ p / 4 * (2 * ‖w‖) + p / 4 * ‖w‖ := by
          rw [hLsdef]; nlinarith
      _ ≤ p * ‖w‖ := by nlinarith
  have hζU : ∀ t ∈ Icc (0 : ℝ) Ls, ζ t ∈ U := by
    intro t ht
    refine hball ?_
    rw [mem_ball, dist_eq_norm]
    calc ‖ζ t - w‖ ≤ Ls := hζdist t ht
      _ < p * ‖w‖ := by rw [hLsdef]; nlinarith
  have hζ0 : ∀ t ∈ Icc (0 : ℝ) Ls, ζ t ≠ 0 := fun t ht h => by
    have := (hζnorm t ht).1; rw [h, norm_zero] at this; linarith
  have hζL : ζ Ls = w := by simp [hζdef]
  have hζd : ∀ t : ℝ, HasDerivAt ζ (σ : ℂ) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => ((s - Ls : ℝ) : ℂ)) (1 : ℂ) t := by
      have := ((hasDerivAt_id t).sub_const Ls).ofReal_comp
      simpa using this
    have h2 := (h1.const_mul (σ : ℂ)).const_add w
    simpa [hζdef] using h2
  -- points of the polygon and of the segment
  set P : ℂ → AdditiveLateralPoint S := fun ξ => (z, ξ, a) with hPdef
  have hUdom : ∀ ξ ∈ U, ξ ∈ G.domain upper q R := fun ξ h =>
    Set.mem_union_left _ (Set.mem_union_left _ h)
  have hPU : ∀ ξ ∈ U,
      P ξ ∈ additiveAParameterDomain G S L.profileRadius L.parameterRadius upper q R ∧
      lateralFormalArguments G S upper q R (P ξ) ∈ formalRoom S (ρ₀ / 8) η₀ := by
    intro ξ h
    obtain ⟨h1, h2⟩ := lateral_formal_room L hε0 (by linarith) hq hR (x := P ξ) hz (hUdom ξ h) ha
    refine ⟨h1, formalRoom_mono₂ S ?_ ?_ h2⟩
    · have : min S.profileRadius (1 / 4) ≤ ρ₀ := min_le_min le_rfl (by norm_num)
      have hm0 : 0 ≤ min S.profileRadius (1 / 4) := le_min hSρ.le (by norm_num)
      nlinarith
    · have := L.parameterRadius_small
      have := L.parameterRadius_positive
      rw [hη₀def]; nlinarith
  have hroomsub : formalRoom S (ρ₀ / 8) η₀ ⊆ formalRoom S ρ₀ η₀ :=
    formalRoom_mono S (by linarith)
  have hroomsub2 : formalRoom S (ρ₀ / 8) η₀ ⊆ formalRoom S (ρ₀ / 4) η₀ :=
    formalRoom_mono S (by linarith)
  have hPan : AnalyticOnNhd ℂ P U :=
    analyticOnNhd_const.prod (analyticOnNhd_id.prod analyticOnNhd_const)
  have hcore : ∀ t ∈ Icc (0 : ℝ) Ls, P (ζ t) ∈ lateralCore L ε (p / 4) upper q R :=
    fun t ht => ⟨hz, hζU t ht, (hζball t ht).trans hball, ha⟩
  -- the linear slope and its primitive
  obtain ⟨-, hlinan, -⟩ := slope_entry_analytic L (upper := upper) hq hR
  set lam : ℂ → ℂ := fun ξ => additiveALinearSlope G S upper q R (P ξ)
    (L.graph upper q R (P ξ)) with hlamdef
  obtain ⟨Λ, hΛ⟩ := exists_polygon_primitive G upper hq0 hR (f := lam)
    (hlinan.comp hPan (fun ξ h => (hPU ξ h).1))
  set cc : ℂ → ℂ := fun ξ => u * Complex.exp (Λ ξ - Λ w) with hccdef
  have hccd : ∀ ξ ∈ U, HasDerivAt cc (lam ξ * cc ξ) ξ := by
    intro ξ h
    have := (((hΛ ξ h).sub_const (Λ w)).cexp).const_mul u
    exact this.congr_deriv (by simp only [hccdef]; ring)
  have hccw : cc w = u := by simp [hccdef]
  -- the slope is small compared with the lateral variable
  have hfieldU := fun ξ (h : ξ ∈ U) => neighbor_field_estimates L hq hR (hPU ξ h).1
  have hgsmall : ∀ ξ ∈ U, ‖L.graph upper q R (P ξ)‖ ≤ S.stateRadius / 64 := by
    intro ξ h
    have h1 := L.graph_small upper q R (P ξ) hq hR (hPU ξ h).1
    linarith
  have hlamre : ∀ t ∈ Icc (0 : ℝ) Ls, ∀ s ∈ Icc (0 : ℝ) 1,
      1 / 2 ≤ ((σ : ℂ) * lam (w + (s : ℂ) * (ζ t - w))).re := by
    intro t ht s hs
    have hseg : w + (s : ℂ) * (ζ t - w) = ζ (Ls - s * (Ls - t)) := by
      simp only [hζdef]; push_cast; ring
    have hmem : Ls - s * (Ls - t) ∈ Icc (0 : ℝ) Ls := by
      constructor <;> nlinarith [hs.1, hs.2, ht.1, ht.2]
    rw [hseg]
    set ξ := ζ (Ls - s * (Ls - t)) with hξdef
    have hξU := hζU _ hmem
    obtain ⟨hZ, -, hsl⟩ := hfieldU ξ hξU
    have hsl' := hsl (L.graph upper q R (P ξ)) (by linarith [hgsmall ξ hξU])
    have hξn := (hζnorm _ hmem).1
    have hξ0 := hζ0 _ hmem
    have e : (σ : ℂ) * lam ξ = 1 + lateralSlowProfiles G S.slow upper q R (P ξ)
        (Fin.last S.slow.count) + (σ : ℂ) * (additiveAStateSlope G S upper q R (P ξ)
          (L.graph upper q R (P ξ)) / ξ) := by
      simp only [hlamdef, additiveALinearSlope, hPdef]
      linear_combination (1 + lateralSlowProfiles G S.slow upper q R (z, ξ, a)
        (Fin.last S.slow.count)) * hσ2
    rw [e]
    have h1 : ‖(σ : ℂ) * (additiveAStateSlope G S upper q R (P ξ)
        (L.graph upper q R (P ξ)) / ξ)‖ ≤ 1 / 4 := by
      rw [norm_mul, hσn, one_mul, norm_div]
      rw [div_le_iff₀ (norm_pos_iff.mpr hξ0)]
      have : 2 * B / S.stateRadius ≤ 1 / 4 * (‖w‖ / 2) := by
        rw [div_le_iff₀ hSr]; rw [div_le_iff₀ hSr] at hwbig; nlinarith
      linarith
    have h2 := Complex.abs_re_le_norm (lateralSlowProfiles G S.slow upper q R (P ξ)
      (Fin.last S.slow.count))
    have h3 := Complex.abs_re_le_norm ((σ : ℂ) * (additiveAStateSlope G S upper q R (P ξ)
        (L.graph upper q R (P ξ)) / ξ))
    simp only [Complex.add_re, Complex.one_re]
    have := neg_abs_le (lateralSlowProfiles G S.slow upper q R (P ξ) (Fin.last S.slow.count)).re
    have := neg_abs_le ((σ : ℂ) * (additiveAStateSlope G S upper q R (P ξ)
        (L.graph upper q R (P ξ)) / ξ)).re
    linarith
  have hccnorm : ∀ t ∈ Icc (0 : ℝ) Ls, ‖cc (ζ t)‖ ≤ ‖u‖ * Real.exp (-(1 / 2 * (Ls - t))) := by
    intro t ht
    have hre := re_sub_le_of_segment (μ := Λ) (μ' := lam) (A := w) (B := ζ t)
      (κ := -(1 / 2 * (Ls - t)))
      (fun s hs => by
        have hseg : w + (s : ℂ) * (ζ t - w) = ζ (Ls - s * (Ls - t)) := by
          simp only [hζdef]; push_cast; ring
        have hmem : Ls - s * (Ls - t) ∈ Icc (0 : ℝ) Ls := by
          constructor <;> nlinarith [hs.1, hs.2, ht.1, ht.2]
        rw [hseg]; exact hΛ _ (hζU _ hmem))
      (fun s hs => by
        have hd : ζ t - w = -(σ : ℂ) * ((Ls - t : ℝ) : ℂ) := by
          simp only [hζdef]; push_cast; ring
        have h1 := hlamre t ht s hs
        set ξs := w + (s : ℂ) * (ζ t - w) with hξs
        rw [hd]
        have e : (lam ξs * (-(σ : ℂ) * ((Ls - t : ℝ) : ℂ))).re =
            -((σ : ℂ) * lam ξs).re * (Ls - t) := by
          rw [show lam ξs * (-(σ : ℂ) * ((Ls - t : ℝ) : ℂ)) =
            -(((σ : ℂ) * lam ξs) * ((Ls - t : ℝ) : ℂ)) by ring]
          rw [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
          ring
        rw [e]
        have : 0 ≤ Ls - t := by linarith [ht.2]
        nlinarith)
    simp only [hccdef, norm_mul, Complex.norm_exp]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (norm_nonneg _)
  have hccr : ∀ t ∈ Icc (0 : ℝ) Ls, ‖cc (ζ t)‖ ≤ r₁ := by
    intro t ht
    have h1 := hccnorm t ht
    have h2 : Real.exp (-(1 / 2 * (Ls - t))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [ht.2])
    calc ‖cc (ζ t)‖ ≤ ‖u‖ * 1 := h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      _ ≤ r₁ := by linarith
  have hcc0 : ∀ t ∈ Icc (0 : ℝ) Ls, cc (ζ t) ≠ 0 := by
    intro t _
    simp only [hccdef]
    exact mul_ne_zero hu0 (Complex.exp_ne_zero _)
  -- the functions along the polygon
  set hh : ℂ → ℂ := fun ξ => Complex.exp (-G.logarithm upper q R ξ) with hhdef
  have hhinv : ∀ ξ ∈ U, hh ξ = ξ⁻¹ := by
    intro ξ h
    simp only [hhdef, Complex.exp_neg, G.exponential upper q R ξ hq hR (hUdom ξ h)]
  set X : ℂ → FormalPoint S := fun ξ => lateralFormalArguments G S upper q R (P ξ) with hXdef
  set J' := J + 1 with hJ'def
  have hJ'1 : 1 ≤ J' := by omega
  set Yf : ℂ → ℂ := fun ξ => L.transform upper q R (P ξ) (cc ξ) with hYfdef
  set Vf : ℂ → ℂ := fun ξ => L.graph upper q R (P ξ) with hVfdef
  set Yh : ℂ → ℂ := fun ξ => ∑ j ∈ Finset.range J', hh ξ ^ j * formalTransform S j (X ξ) (cc ξ)
    with hYhdef
  set Vh : ℂ → ℂ := fun ξ => ∑ j ∈ Finset.range J', hh ξ ^ j * formalGraph S j (X ξ) with hVhdef
  set g : ℂ → ℂ → ℂ := fun ξ y => formalField S (X ξ) y with hgdef
  set dg : ℂ → ℂ := fun ξ => formalDiagonal S (X ξ) with hdgdef
  set sV : ℂ → ℂ := fun ξ => formalStateSlope S (X ξ) (Vf ξ) with hsVdef
  set sh : ℂ → ℂ := fun ξ => formalSlopeTrunc S J' (X ξ) (hh ξ) with hshdef
  set dP : ℂ → ℂ := fun ξ => deriv (fun u' => formalTransformPartial S J' (X ξ) u' (hh ξ)) (cc ξ)
    with hdPdef
  set ρc : ℂ → ℂ := fun ξ => formalTransformResidual S J' (X ξ) (cc ξ) (hh ξ) with hρcdef
  set ρ0 : ℂ → ℂ := fun ξ => formalTransformResidual S J' (X ξ) 0 (hh ξ) with hρ0def
  set SumT : ℂ → ℂ := fun ξ => ∑ j ∈ Finset.range J', hh ξ ^ (j + 1) *
    (formalEuler S (fun Y => formalTransform S j Y (cc ξ)) (X ξ) -
      (j : ℂ) * formalTransform S j (X ξ) (cc ξ)) with hSumTdef
  set SumG : ℂ → ℂ := fun ξ => ∑ j ∈ Finset.range J', hh ξ ^ (j + 1) *
    (formalEuler S (formalGraph S j) (X ξ) - (j : ℂ) * formalGraph S j (X ξ)) with hSumGdef
  -- identifications with the formal objects
  have hEq : ∀ ξ ∈ U, ∀ y : ℂ, additiveAEquation G S upper q R (P ξ) y =
      dg ξ * y + hh ξ * g ξ y := by
    intro ξ h y
    simp only [additiveAEquation, hdgdef, hgdef, hXdef]
    rw [formalDiagonal_lateral, additiveAFieldValue_eq_formalField, hhinv ξ h]
    have : (P ξ).2.1 = ξ := rfl
    rw [this, div_eq_inv_mul]
  have hlamf : ∀ ξ ∈ U, lam ξ = dg ξ + hh ξ * sV ξ := by
    intro ξ h
    simp only [hlamdef, additiveALinearSlope, hdgdef, hsVdef, hXdef, hVfdef]
    rw [formalDiagonal_lateral, additiveAStateSlope_eq_formalStateSlope, hhinv ξ h]
    have : (P ξ).2.1 = ξ := rfl
    rw [this, div_eq_inv_mul]
  have hYhP : ∀ ξ, Yh ξ = formalTransformPartial S J' (X ξ) (cc ξ) (hh ξ) := by
    intro ξ
    simp only [hYhdef, formalTransformPartial]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hVhP : ∀ ξ ∈ U, Vh ξ = formalTransformPartial S J' (X ξ) 0 (hh ξ) := by
    intro ξ h
    simp only [hVhdef, formalTransformPartial]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(formal_transform_at_zero S hρ₀ hρS hρ1 hη₀ le_rfl j (X ξ) (hroomsub (hPU ξ h).2)).1]
    ring
  have hVhG : ∀ ξ, Vh ξ = formalGraphTrunc S J' (X ξ) (hh ξ) := by
    intro ξ
    simp only [hVhdef, formalGraphTrunc]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hρ0G : ∀ ξ ∈ U, ρ0 ξ = formalGraphResidual S J' (X ξ) (hh ξ) := fun ξ h =>
    (formal_transform_residual_order S hρ₀ hρS hρ1 hη₀ le_rfl J' (hroomsub (hPU ξ h).2)).2 _
  -- derivatives along the polygon, at the points of the segment
  have hUT : IsOpen (formalRoom S ρ₀ η₀ ×ˢ Metric.ball (0 : ℂ) (S.stateRadius / 4)) :=
    hUopen.prod isOpen_ball
  have hYd : ∀ t ∈ Icc (0 : ℝ) Ls, HasDerivAt Yf (dg (ζ t) * Yf (ζ t) + hh (ζ t) * g (ζ t) (Yf (ζ t)))
      (ζ t) := by
    intro t ht
    set ξ := ζ t
    have hξ := hζU t ht
    have hcs : ‖cc ξ‖ < L.stateRadius := by linarith [hccr t ht]
    have hcur := transform_curve_hasDerivAt L hq hR (z := z) (a := a) (hPU ξ hξ).1 hcs (hccd ξ hξ)
    have hlin := L.linearization upper q R (P ξ) (cc ξ) hq hR (hPU ξ hξ).1 hcs
    refine hcur.congr_deriv ?_
    rw [← hEq ξ hξ, ← hlin]
    simp only [hlamdef, hPdef]
    ring
  have hVd : ∀ t ∈ Icc (0 : ℝ) Ls, HasDerivAt Vf (dg (ζ t) * Vf (ζ t) + hh (ζ t) * g (ζ t) (Vf (ζ t)))
      (ζ t) := by
    intro t ht
    rw [← hEq _ (hζU t ht)]
    exact L.graph_equation upper q R (P (ζ t)) hq hR (hPU _ (hζU t ht)).1
  have hYhd : ∀ t ∈ Icc (0 : ℝ) Ls, HasDerivAt Yh (SumT (ζ t) + dP (ζ t) * (lam (ζ t) * cc (ζ t)))
      (ζ t) := by
    intro t ht
    set ξ := ζ t
    have hξ := hζU t ht
    have hmem : (X ξ, cc ξ) ∈ formalRoom S ρ₀ η₀ ×ˢ Metric.ball (0 : ℂ) (S.stateRadius / 4) := by
      refine ⟨hroomsub (hPU ξ hξ).2, ?_⟩
      rw [mem_ball_zero_iff]
      have := hccr t ht
      linarith
    have h := formal_partial_curve_hasDerivAt G S hq hR (F := formalTransform S) hUT
      (fun j => (hTan j).1) (z := z) (a := a) (hUdom ξ hξ) (hccd ξ hξ) hmem J'
    have hder : deriv (fun u' => ∑ j ∈ Finset.range J', Complex.exp (-G.logarithm upper q R ξ) ^ j *
        formalTransform S j (lateralFormalArguments G S upper q R (z, ξ, a)) u') (cc ξ) = dP ξ := by
      simp only [hdPdef, formalTransformPartial, hXdef, hhdef, hPdef]
      congr 1
      funext u'
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hder] at h
    exact h
  have hVhd : ∀ t ∈ Icc (0 : ℝ) Ls, HasDerivAt Vh (SumG (ζ t)) (ζ t) := by
    intro t ht
    have hξ := hζU t ht
    exact formal_partial_hasDerivAt G S hq hR (f := formalGraph S) hUopen hgan (z := z) (a := a)
      (hUdom _ hξ) (hroomsub (hPU _ hξ).2) J'
  -- the key identity
  set Ef : ℂ → ℂ := fun ξ => (Yf ξ - Vf ξ) - (Yh ξ - Vh ξ) with hEfdef
  set DE : ℂ → ℂ := fun ξ => (dg ξ * Yf ξ + hh ξ * g ξ (Yf ξ)) - (dg ξ * Vf ξ + hh ξ * g ξ (Vf ξ)) -
    ((SumT ξ + dP ξ * (lam ξ * cc ξ)) - SumG ξ) with hDEdef
  have hkey : ∀ t ∈ Icc (0 : ℝ) Ls, DE (ζ t) - lam (ζ t) * Ef (ζ t) =
      hh (ζ t) * (((g (ζ t) (Yf (ζ t)) - g (ζ t) (Vf (ζ t))) -
          (g (ζ t) (Yh (ζ t)) - g (ζ t) (Vh (ζ t)))) - sV (ζ t) * Ef (ζ t)) -
        (ρc (ζ t) - ρ0 (ζ t)) - hh (ζ t) * (sV (ζ t) - sh (ζ t)) * cc (ζ t) * dP (ζ t) := by
    intro t ht
    set ξ := ζ t
    have hξ := hζU t ht
    have e1 : ρc ξ = SumT ξ + (dg ξ + hh ξ * sh ξ) * (cc ξ * dP ξ) - dg ξ * Yh ξ -
        hh ξ * g ξ (Yh ξ) := by
      simp only [hρcdef, formalTransformResidual, hSumTdef, hdgdef, hshdef, hdPdef, hgdef]
      rw [hYhP ξ]
    have e2 : ρ0 ξ = SumG ξ - dg ξ * Vh ξ - hh ξ * g ξ (Vh ξ) := by
      rw [hρ0G ξ hξ]
      simp only [formalGraphResidual, hSumGdef, hdgdef, hgdef]
      rw [hVhG ξ]
    rw [e1, e2, hlamf ξ hξ]
    simp only [hDEdef, hEfdef]
    rw [hlamf ξ hξ]
    ring
  -- pointwise bounds along the segment
  have hhw : ∀ t ∈ Icc (0 : ℝ) Ls, ‖hh (ζ t)‖ ≤ 2 / ‖w‖ := by
    intro t ht
    rw [hhinv _ (hζU t ht), norm_inv]
    have := (hζnorm t ht).1
    rw [inv_le_comm₀ (norm_pos_iff.mpr (hζ0 t ht)) (by positivity)]
    calc (2 / ‖w‖)⁻¹ = ‖w‖ / 2 := by rw [inv_div]
      _ ≤ ‖ζ t‖ := this
  have hhJ : ∀ c' : ℝ, 0 < c' → c ≤ c' / 4 → ∀ t ∈ Icc (0 : ℝ) Ls, ‖hh (ζ t)‖ ≤ c' / J' := by
    intro c' hc' hcc' t ht
    refine (hhw t ht).trans ?_
    rw [div_le_div_iff₀ hwpos (by positivity)]
    have : (J' : ℝ) = J + 1 := by push_cast [hJ'def]; ring
    rw [this]
    have := hJw.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcc' (by norm_num))
      hwpos.le)
    linarith
  have hJξ : ∀ c' : ℝ, 0 < c' → c ≤ c' / 4 → ∀ t ∈ Icc (0 : ℝ) Ls, (J' : ℝ) ≤ c' * ‖ζ t‖ := by
    intro c' hc' hcc' t ht
    have h1 := (hζnorm t ht).1
    have : (J' : ℝ) = J + 1 := by push_cast [hJ'def]; ring
    rw [this]
    have h2 : (J : ℝ) + 1 ≤ c' / 2 * ‖w‖ := by
      have := hJw.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcc' (by norm_num))
        hwpos.le)
      linarith
    nlinarith
  have hpow : ∀ t ∈ Icc (0 : ℝ) Ls, ‖ζ t‖ ^ (-(J' : ℝ)) ≤ (2 / ‖w‖) ^ J' := by
    intro t ht
    have hn := norm_pos_iff.mpr (hζ0 t ht)
    rw [Real.rpow_neg hn.le, Real.rpow_natCast, ← inv_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ J'
    rw [inv_le_comm₀ hn (by positivity), inv_div]
    exact (hζnorm t ht).1
  set Gg := Kg ^ (J' + 1) * (J'.factorial : ℝ) * (2 / ‖w‖) ^ J' with hGgdef
  set Gs := Ks ^ (J' + 1) * (J'.factorial : ℝ) * (2 / ‖w‖) ^ J' with hGsdef
  set Gr := ((J' : ℝ) * (2 / ‖w‖) / cT) ^ J' with hGrdef
  have hptb : ∀ t ∈ Icc (0 : ℝ) Ls,
      ‖Yf (ζ t) - Vf (ζ t) - cc (ζ t)‖ ≤ ‖cc (ζ t)‖ ^ 2 / (4 * L.stateRadius) ∧
      ‖Yh (ζ t) - Vh (ζ t) - cc (ζ t)‖ ≤ M2 * ‖hh (ζ t)‖ * ‖cc (ζ t)‖ ^ 2 ∧
      ‖ρc (ζ t) - ρ0 (ζ t)‖ ≤ MT * ‖cc (ζ t)‖ * Gr ∧ ‖dP (ζ t)‖ ≤ 2 ∧
      ‖Vf (ζ t) - Vh (ζ t)‖ ≤ Gg ∧ ‖sV (ζ t) - sh (ζ t)‖ ≤ Gs ∧ ‖Vh (ζ t)‖ ≤ S.stateRadius / 16 := by
    intro t ht
    set ξ := ζ t
    have hξ := hζU t ht
    have hcr := hccr t ht
    have hccs : ‖cc ξ‖ < L.stateRadius := by linarith
    obtain ⟨hT1, -, hT3⟩ := hTres J' hJ'1 (X ξ) (hPU ξ hξ).2 (cc ξ) (by linarith)
      (hh ξ) (hhJ cT hcT hcT' t ht)
    have hT2 := hquad J' hJ'1 (X ξ) (hPU ξ hξ).2 (cc ξ) (by linarith) (hh ξ) (hhJ c2 hc2 hc2' t ht)
    have hTq := transform_quadratic L hq hR (hPU ξ hξ).1 hccs
    have hg := hgraph upper q R (P ξ) J' hq hR (hcore t ht) hJ'1 (hJξ cg hcg hcg' t ht)
    have hs := hslope upper q R (P ξ) J' hq hR (hcore t ht) hJ'1 (hJξ cs hcs hcs' t ht)
    have hgt := (hgres J' hJ'1 (X ξ) (formalRoom_mono S (by linarith) (hPU ξ hξ).2) (hh ξ)
      (hhJ cgr hcgr hcgr' t ht)).1
    have hpw := hpow t ht
    refine ⟨hTq, ?_, ?_, hT3, ?_, ?_, ?_⟩
    · rw [hYhP, hVhP ξ hξ]; exact hT2
    · rw [hρcdef, hρ0def]
      refine hT1.trans ?_
      rw [hGrdef]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ J')
        (by positivity)
      have := hhw t ht
      gcongr
    · have e : Vh ξ = additiveASlowPartial L (formalCoeffs S) .graph J' upper q R (P ξ) := rfl
      rw [e]
      refine hg.trans ?_
      rw [hGgdef]
      exact mul_le_mul_of_nonneg_left hpw (by positivity)
    · have e1 : sV ξ = additiveAStateSlope G S upper q R (P ξ) (L.graph upper q R (P ξ)) := by
        rw [additiveAStateSlope_eq_formalStateSlope]
      have e2 : sh ξ = additiveASlowPartial L (formalCoeffs S) .slope J' upper q R (P ξ) := by
        simp only [hshdef, formalSlopeTrunc, additiveASlowPartial, formalCoeffs, hXdef, hhdef]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [e1, e2]
      refine hs.trans ?_
      rw [hGsdef]
      exact mul_le_mul_of_nonneg_left hpw (by positivity)
    · rw [hVhG ξ]; exact hgt
  -- the normalized difference along the segment
  set e : ℝ → ℂ := fun t => Ef (ζ t) / cc (ζ t) with hedef
  set Fe : ℝ → ℂ := fun t => (σ : ℂ) * (DE (ζ t) - lam (ζ t) * Ef (ζ t)) / cc (ζ t) with hFedef
  have hed : ∀ t ∈ Icc (0 : ℝ) Ls, HasDerivAt e (Fe t) t := by
    intro t ht
    have hξ := hζU t ht
    have h1 : HasDerivAt Ef (DE (ζ t)) (ζ t) := by
      have := ((hYd t ht).sub (hVd t ht)).sub ((hYhd t ht).sub (hVhd t ht))
      exact this
    have h2 := h1.comp t (hζd t)
    have h3 := (hccd (ζ t) hξ).comp t (hζd t)
    have h4 := h2.div h3 (hcc0 t ht)
    refine h4.congr_deriv ?_
    have hc0 := hcc0 t ht
    simp only [hFedef, Function.comp]
    field_simp
  set Ke := 2 / ‖w‖ * CN * (4 * r₁) with hKedef
  set β := 2 / ‖w‖ * (2 * CN * Gg + 2 * Gs) + MT * Gr with hβdef
  have hKe : 0 ≤ Ke := by positivity
  have hβ0 : 0 ≤ β := by positivity
  have hFe : ∀ t ∈ Icc (0 : ℝ) Ls, ‖Fe t‖ ≤ Ke * ‖e t‖ + β := by
    intro t ht
    set ξ := ζ t
    have hξ := hζU t ht
    obtain ⟨hΦ, hΦh, hρ, hdP, hVV, hss, hVh⟩ := hptb t ht
    have hc0 := hcc0 t ht
    have hcn : 0 < ‖cc ξ‖ := norm_pos_iff.mpr hc0
    have hcr := hccr t ht
    have hhn := hhw t ht
    -- sizes of the fiber parts
    have hΦn : ‖Yf ξ - Vf ξ‖ ≤ 2 * ‖cc ξ‖ := by
      have h1 : ‖cc ξ‖ ^ 2 / (4 * L.stateRadius) ≤ ‖cc ξ‖ := by
        rw [div_le_iff₀ (by positivity)]
        have : ‖cc ξ‖ ≤ 4 * L.stateRadius := by linarith
        nlinarith [norm_nonneg (cc ξ)]
      have := norm_sub_norm_le (Yf ξ - Vf ξ) (cc ξ)
      linarith
    have hΦhn : ‖Yh ξ - Vh ξ‖ ≤ 2 * ‖cc ξ‖ := by
      have h1 : M2 * ‖hh ξ‖ * ‖cc ξ‖ ^ 2 ≤ ‖cc ξ‖ := by
        have ha1 : M2 * ‖hh ξ‖ * ‖cc ξ‖ ≤ M2 * (2 / ‖w‖) * r₁ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hhn hM2.le) hcr (norm_nonneg _) (by positivity)
        have ha2 : M2 * (2 / ‖w‖) * r₁ ≤ 1 := by
          rw [show M2 * (2 / ‖w‖) * r₁ = 2 * M2 * r₁ / ‖w‖ by ring, div_le_one hwpos]
          linarith
        have ha3 : M2 * ‖hh ξ‖ * ‖cc ξ‖ ^ 2 = (M2 * ‖hh ξ‖ * ‖cc ξ‖) * ‖cc ξ‖ := by ring
        rw [ha3]
        calc (M2 * ‖hh ξ‖ * ‖cc ξ‖) * ‖cc ξ‖ ≤ 1 * ‖cc ξ‖ :=
              mul_le_mul_of_nonneg_right (ha1.trans ha2) (norm_nonneg _)
          _ = ‖cc ξ‖ := one_mul _
      have := norm_sub_norm_le (Yh ξ - Vh ξ) (cc ξ)
      linarith
    have hVfn : ‖Vf ξ‖ ≤ S.stateRadius / 8 := by linarith [hgsmall ξ hξ]
    have hr₁8 : 2 * r₁ ≤ S.stateRadius / 8 := by
      have : r₀ / 4 = S.stateRadius / 32 := by rw [hr₀def]; ring
      linarith
    have hsd := field_second_difference L hq hR (hPU ξ hξ).1 (V := Vf ξ) (V' := Vh ξ)
      (Φ := Yf ξ - Vf ξ) (Φ' := Yh ξ - Vh ξ) hVfn (by linarith) (by linarith) (by linarith)
    rw [add_sub_cancel, add_sub_cancel, additiveAFieldValue_eq_formalField,
      additiveAFieldValue_eq_formalField, additiveAFieldValue_eq_formalField,
      additiveAFieldValue_eq_formalField, additiveAStateSlope_eq_formalStateSlope] at hsd
    have hEfe : Ef ξ = (Yf ξ - Vf ξ) - (Yh ξ - Vh ξ) := rfl
    have hsd' : ‖((g ξ (Yf ξ) - g ξ (Vf ξ)) - (g ξ (Yh ξ) - g ξ (Vh ξ))) - sV ξ * Ef ξ‖ ≤
        CN * ((2 * ‖cc ξ‖ + 2 * ‖cc ξ‖) * ‖Ef ξ‖ + 2 * ‖cc ξ‖ * ‖Vf ξ - Vh ξ‖) := by
      refine hsd.trans ?_
      rw [← hCNdef]
      refine mul_le_mul_of_nonneg_left ?_ hCN
      have h1 : ‖Ef ξ‖ = ‖(Yf ξ - Vf ξ) - (Yh ξ - Vh ξ)‖ := rfl
      rw [h1]
      gcongr
    have heq : ‖Fe t‖ = ‖DE ξ - lam ξ * Ef ξ‖ / ‖cc ξ‖ := by
      show ‖(σ : ℂ) * (DE ξ - lam ξ * Ef ξ) / cc ξ‖ = _
      rw [norm_div, norm_mul, hσn, one_mul]
    rw [heq, hkey t ht, div_le_iff₀ hcn]
    have hen : ‖e t‖ * ‖cc ξ‖ = ‖Ef ξ‖ := by
      show ‖Ef ξ / cc ξ‖ * ‖cc ξ‖ = ‖Ef ξ‖
      rw [norm_div, div_mul_cancel₀ _ (ne_of_gt hcn)]
    calc ‖hh ξ * (((g ξ (Yf ξ) - g ξ (Vf ξ)) - (g ξ (Yh ξ) - g ξ (Vh ξ))) - sV ξ * Ef ξ) -
          (ρc ξ - ρ0 ξ) - hh ξ * (sV ξ - sh ξ) * cc ξ * dP ξ‖
        ≤ ‖hh ξ‖ * (CN * ((2 * ‖cc ξ‖ + 2 * ‖cc ξ‖) * ‖Ef ξ‖ + 2 * ‖cc ξ‖ * ‖Vf ξ - Vh ξ‖)) +
          MT * ‖cc ξ‖ * Gr + ‖hh ξ‖ * Gs * ‖cc ξ‖ * 2 := by
          refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
            (add_le_add ?_ hρ)) ?_)
          · rw [norm_mul]; exact mul_le_mul_of_nonneg_left hsd' (norm_nonneg _)
          · rw [norm_mul, norm_mul, norm_mul]
            gcongr
      _ ≤ (Ke * ‖e t‖ + β) * ‖cc ξ‖ := by
          rw [← hen]
          have hEf0 : 0 ≤ ‖e t‖ := norm_nonneg _
          have hc' : 0 ≤ ‖cc ξ‖ := norm_nonneg _
          have hGg0 : 0 ≤ Gg := by positivity
          have hGs0 : 0 ≤ Gs := by positivity
          have hGr0 : 0 ≤ Gr := by positivity
          have hhn0 : 0 ≤ ‖hh ξ‖ := norm_nonneg _
          have hw2 : 0 ≤ 2 / ‖w‖ := by positivity
          simp only [hKedef, hβdef]
          have h1 : ‖hh ξ‖ * (CN * ((2 * ‖cc ξ‖ + 2 * ‖cc ξ‖) * (‖e t‖ * ‖cc ξ‖))) ≤
              2 / ‖w‖ * CN * (4 * r₁) * ‖e t‖ * ‖cc ξ‖ := by
            have : (2 * ‖cc ξ‖ + 2 * ‖cc ξ‖) ≤ 4 * r₁ := by linarith
            calc ‖hh ξ‖ * (CN * ((2 * ‖cc ξ‖ + 2 * ‖cc ξ‖) * (‖e t‖ * ‖cc ξ‖)))
                = ‖hh ξ‖ * CN * (2 * ‖cc ξ‖ + 2 * ‖cc ξ‖) * (‖e t‖ * ‖cc ξ‖) := by ring
              _ ≤ 2 / ‖w‖ * CN * (4 * r₁) * (‖e t‖ * ‖cc ξ‖) := by gcongr
              _ = _ := by ring
          have h2 : ‖hh ξ‖ * (CN * (2 * ‖cc ξ‖ * ‖Vf ξ - Vh ξ‖)) ≤ 2 / ‖w‖ * (2 * CN * Gg) * ‖cc ξ‖ := by
            calc ‖hh ξ‖ * (CN * (2 * ‖cc ξ‖ * ‖Vf ξ - Vh ξ‖))
                = ‖hh ξ‖ * (2 * CN * ‖Vf ξ - Vh ξ‖) * ‖cc ξ‖ := by ring
              _ ≤ 2 / ‖w‖ * (2 * CN * Gg) * ‖cc ξ‖ := by gcongr
          have h3 : ‖hh ξ‖ * Gs * ‖cc ξ‖ * 2 ≤ 2 / ‖w‖ * (2 * Gs) * ‖cc ξ‖ := by
            calc ‖hh ξ‖ * Gs * ‖cc ξ‖ * 2 = ‖hh ξ‖ * (2 * Gs) * ‖cc ξ‖ := by ring
              _ ≤ 2 / ‖w‖ * (2 * Gs) * ‖cc ξ‖ := by gcongr
          have e4 : ‖hh ξ‖ * (CN * ((2 * ‖cc ξ‖ + 2 * ‖cc ξ‖) * (‖e t‖ * ‖cc ξ‖) +
              2 * ‖cc ξ‖ * ‖Vf ξ - Vh ξ‖)) = ‖hh ξ‖ * (CN * ((2 * ‖cc ξ‖ + 2 * ‖cc ξ‖) *
              (‖e t‖ * ‖cc ξ‖))) + ‖hh ξ‖ * (CN * (2 * ‖cc ξ‖ * ‖Vf ξ - Vh ξ‖)) := by ring
          rw [e4]
          nlinarith
  have hgron := norm_le_of_norm_deriv_le_add hLs.le hKe hβ0 hed hFe
  -- the starting value
  have ht0 : (0 : ℝ) ∈ Icc (0 : ℝ) Ls := ⟨le_rfl, hLs.le⟩
  have he0 : ‖e 0‖ ≤ A₀ * Real.exp (-(p / 8 * ‖w‖)) := by
    obtain ⟨hΦ, hΦh, -⟩ := hptb 0 ht0
    have hc0 := hcc0 0 ht0
    have hcn : 0 < ‖cc (ζ 0)‖ := norm_pos_iff.mpr hc0
    have hh1 : ‖hh (ζ 0)‖ ≤ 1 := (hhw 0 ht0).trans (by rw [div_le_one hwpos]; linarith)
    have hEf : ‖Ef (ζ 0)‖ ≤ (1 / (4 * L.stateRadius) + M2) * ‖cc (ζ 0)‖ ^ 2 := by
      have e1 : Ef (ζ 0) = (Yf (ζ 0) - Vf (ζ 0) - cc (ζ 0)) - (Yh (ζ 0) - Vh (ζ 0) - cc (ζ 0)) := by
        simp only [hEfdef]; ring
      rw [e1]
      have e2 : ‖cc (ζ 0)‖ ^ 2 / (4 * L.stateRadius) =
          1 / (4 * L.stateRadius) * ‖cc (ζ 0)‖ ^ 2 := by ring
      have h3 : M2 * ‖hh (ζ 0)‖ * ‖cc (ζ 0)‖ ^ 2 ≤ M2 * ‖cc (ζ 0)‖ ^ 2 := by
        calc M2 * ‖hh (ζ 0)‖ * ‖cc (ζ 0)‖ ^ 2 ≤ M2 * 1 * ‖cc (ζ 0)‖ ^ 2 := by gcongr
          _ = M2 * ‖cc (ζ 0)‖ ^ 2 := by ring
      have := norm_sub_le (Yf (ζ 0) - Vf (ζ 0) - cc (ζ 0)) (Yh (ζ 0) - Vh (ζ 0) - cc (ζ 0))
      have e3 : (1 / (4 * L.stateRadius) + M2) * ‖cc (ζ 0)‖ ^ 2 =
          1 / (4 * L.stateRadius) * ‖cc (ζ 0)‖ ^ 2 + M2 * ‖cc (ζ 0)‖ ^ 2 := by ring
      linarith
    have hcb := hccnorm 0 ht0
    have hex : Real.exp (-(1 / 2 * (Ls - 0))) = Real.exp (-(p / 8 * ‖w‖)) := by
      congr 1; rw [hLsdef]; ring
    rw [hex] at hcb
    have hcb' : ‖cc (ζ 0)‖ ≤ r₁ * Real.exp (-(p / 8 * ‖w‖)) :=
      hcb.trans (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le)
    simp only [hedef, norm_div]
    rw [div_le_iff₀ hcn]
    have hco : 0 ≤ 1 / (4 * L.stateRadius) + M2 := by positivity
    calc ‖Ef (ζ 0)‖ ≤ (1 / (4 * L.stateRadius) + M2) * ‖cc (ζ 0)‖ ^ 2 := hEf
      _ = (1 / (4 * L.stateRadius) + M2) * ‖cc (ζ 0)‖ * ‖cc (ζ 0)‖ := by ring
      _ ≤ (1 / (4 * L.stateRadius) + M2) * (r₁ * Real.exp (-(p / 8 * ‖w‖))) * ‖cc (ζ 0)‖ := by
          gcongr
      _ = A₀ * Real.exp (-(p / 8 * ‖w‖)) * ‖cc (ζ 0)‖ := by rw [hA₀def]; ring
  -- the size of the optimal truncation
  set Zs := (J.factorial : ℝ) * ‖w‖ ^ (-(J : ℝ)) with hZsdef
  have hZs : 0 ≤ Zs := by positivity
  have hKeLs : Ke * (Ls - 0) ≤ CN * r₁ := by
    rw [hKedef, hLsdef]
    have e : 2 / ‖w‖ * CN * (4 * r₁) * (p / 4 * ‖w‖ - 0) = 2 * p * (CN * r₁) := by
      field_simp; ring
    rw [e]
    have h0 : 0 ≤ CN * r₁ := by positivity
    have h1 : 2 * p ≤ 1 := by linarith
    exact mul_le_of_le_one_left h0 h1
  have hexp0 : Real.exp (-(p / 8 * ‖w‖)) ≤ Ka ^ (J + 1) * Zs := by
    have := habs ‖w‖ J hwpos hJ (hJc.trans (mul_le_mul_of_nonneg_right hca' hwpos.le))
    simpa [hZsdef, mul_assoc] using this
  have hE0 : ‖e 0‖ ≤ A₀ * (Ka ^ (J + 1) * Zs) :=
    he0.trans (mul_le_mul_of_nonneg_left hexp0 hA0)
  have hnum := fiber_numeric (Kg := Kg) (Ks := Ks) (Ka := Ka) (KT := KT) (cT := cT) (CN := CN)
    (MT := MT) (A₀ := A₀) (Γ := Γ) (p := p) (x := ‖w‖) (E0 := ‖e 0‖) (Gg := Gg) (Gs := Gs)
    (Gr := Gr) (J := J) hKg.le hKs.le hKa hKT.le hcT hCN hMT.le hA0 (Real.exp_pos _).le hp0 hp
    hwpos hJ hJw1 hE0 hGgdef hGsdef hGrdef
  have heL : ‖e Ls‖ ≤ Γ * (A₀ + 2 * (CN + 1) * (Kg + 1) * (Ks + 1) + MT) * Q ^ (J + 1) * Zs := by
    have h2 : Real.exp (Ke * (Ls - 0)) ≤ Γ := Real.exp_le_exp.mpr hKeLs
    have h3 : 0 ≤ ‖e 0‖ + β * (Ls - 0) := by
      have : 0 ≤ β * (Ls - 0) := mul_nonneg hβ0 (by linarith)
      linarith [norm_nonneg (e 0)]
    calc ‖e Ls‖ ≤ (‖e 0‖ + β * (Ls - 0)) * Real.exp (Ke * (Ls - 0)) := hgron
      _ ≤ (‖e 0‖ + β * (Ls - 0)) * Γ := mul_le_mul_of_nonneg_left h2 h3
      _ ≤ _ := hnum
  -- back to order `J`
  have hxw : P w = x := rfl
  have hEfw : Ef w = ((L.transform upper q R x u - L.graph upper q R x) -
      (formalTransformPartial S J' (lateralFormalArguments G S upper q R x) u (hh w) -
        formalTransformPartial S J' (lateralFormalArguments G S upper q R x) 0 (hh w))) := by
    simp only [hEfdef, hYfdef, hVfdef, hxw, hccw]
    rw [hYhP w, hVhP w hwU, hccw]
  have heLs : e Ls = Ef w / u := by simp only [hedef, hζL, hccw]
  have hEfn : ‖Ef w‖ ≤ ‖u‖ * (Γ * (A₀ + 2 * (CN + 1) * (Kg + 1) * (Ks + 1) + MT) * Q ^ (J + 1) * Zs) := by
    have : ‖Ef w‖ = ‖u‖ * ‖e Ls‖ := by rw [heLs, norm_div]; field_simp
    rw [this]; exact mul_le_mul_of_nonneg_left heL (norm_nonneg _)
  -- the last formal term
  have hXw : lateralFormalArguments G S upper q R x ∈ formalRoom S (ρ₀ / 8) η₀ := (hPU w hwU).2
  have hlast : ‖formalTransform S J (lateralFormalArguments G S upper q R x) u -
      formalTransform S J (lateralFormalArguments G S upper q R x) 0‖ ≤
      2 * KT ^ (J + 1) * (J.factorial : ℝ) * (‖u‖ / (r₀ / 4)) := by
    set Xw := lateralFormalArguments G S upper q R x
    have hd : DifferentiableOn ℂ (fun u' => formalTransform S J Xw u' - formalTransform S J Xw 0)
        (Metric.ball 0 (r₀ / 2)) := by
      intro v hv
      rw [mem_ball_zero_iff] at hv
      have h1 := (hTan J).1 (Xw, v) ⟨hroomsub hXw, by rw [mem_ball_zero_iff]; linarith⟩
      have h2 : AnalyticAt ℂ (fun w' : ℂ => (Xw, w')) v := analyticAt_const.prod analyticAt_id
      exact ((h1.comp_of_eq h2 rfl).differentiableAt.sub_const _).differentiableWithinAt
    have h := norm_le_of_iteratedDeriv_zero (f := fun u' => formalTransform S J Xw u' -
        formalTransform S J Xw 0) (ρ := r₀ / 4) (ρ' := r₀ / 2) (M := 2 * KT ^ (J + 1) *
        (J.factorial : ℝ)) (J := 1) (by positivity) (by linarith) hd
      (fun k hk => by
        have : k = 0 := by omega
        subst this
        simp)
      (fun v hv => by
        rw [mem_closedBall_zero_iff] at hv
        have h1 := hTgev J Xw (hroomsub2 hXw) v (by linarith)
        have h2 := hTgev J Xw (hroomsub2 hXw) 0 (by rw [norm_zero]; positivity)
        calc _ ≤ ‖formalTransform S J Xw v‖ + ‖formalTransform S J Xw 0‖ := norm_sub_le _ _
          _ ≤ _ := by linarith)
      (h₀ := u) (by linarith)
    simpa using h
  have hsplit : formalTransformPartial S J' (lateralFormalArguments G S upper q R x) u (hh w) -
      formalTransformPartial S J' (lateralFormalArguments G S upper q R x) 0 (hh w) =
      (formalTransformPartial S J (lateralFormalArguments G S upper q R x) u (hh w) -
        formalTransformPartial S J (lateralFormalArguments G S upper q R x) 0 (hh w)) +
      (formalTransform S J (lateralFormalArguments G S upper q R x) u -
        formalTransform S J (lateralFormalArguments G S upper q R x) 0) * hh w ^ J := by
    simp only [formalTransformPartial, hJ'def, Finset.sum_range_succ]
    ring
  have hhwJ : ‖hh w‖ ^ J = ‖w‖ ^ (-(J : ℝ)) := by
    rw [hhinv w hwU, norm_inv, inv_pow, Real.rpow_neg hwpos.le, Real.rpow_natCast]
  have htarget : (L.transform upper q R x u - L.graph upper q R x) -
      (formalTransformPartial S J (lateralFormalArguments G S upper q R x) u (hh w) -
        formalTransformPartial S J (lateralFormalArguments G S upper q R x) 0 (hh w)) =
      Ef w + (formalTransform S J (lateralFormalArguments G S upper q R x) u -
        formalTransform S J (lateralFormalArguments G S upper q R x) 0) * hh w ^ J := by
    rw [hEfw, hsplit]; ring
  have hgoal : (Complex.exp (-L.geometry.logarithm upper q R x.2.1)) = hh w := rfl
  rw [hgoal, htarget]
  have hKTQ : KT ^ (J + 1) ≤ Q ^ (J + 1) := pow_le_pow_left₀ hKT.le hQKT _
  have hlast' : ‖(formalTransform S J (lateralFormalArguments G S upper q R x) u -
      formalTransform S J (lateralFormalArguments G S upper q R x) 0) * hh w ^ J‖ ≤
      ‖u‖ * (8 / r₀ * Q ^ (J + 1) * Zs) := by
    rw [norm_mul, norm_pow, hhwJ]
    calc _ ≤ 2 * KT ^ (J + 1) * (J.factorial : ℝ) * (‖u‖ / (r₀ / 4)) * ‖w‖ ^ (-(J : ℝ)) :=
          mul_le_mul_of_nonneg_right hlast (by positivity)
      _ = ‖u‖ * (8 / r₀ * KT ^ (J + 1) * Zs) := by rw [hZsdef]; field_simp; ring
      _ ≤ ‖u‖ * (8 / r₀ * Q ^ (J + 1) * Zs) := by gcongr
  have hKJ : Acoef * Q ^ (J + 1) ≤ K ^ (J + 1) := by
    show Acoef * Q ^ (J + 1) ≤ ((1 + Acoef) * Q) ^ (J + 1)
    have h1 : Acoef ≤ (1 + Acoef) ^ (J + 1) := by
      calc Acoef ≤ 1 + Acoef := by linarith
        _ = (1 + Acoef) ^ 1 := (pow_one _).symm
        _ ≤ (1 + Acoef) ^ (J + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    calc Acoef * Q ^ (J + 1) ≤ (1 + Acoef) ^ (J + 1) * Q ^ (J + 1) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ((1 + Acoef) * Q) ^ (J + 1) := (mul_pow _ _ _).symm
  calc ‖Ef w + (formalTransform S J (lateralFormalArguments G S upper q R x) u -
        formalTransform S J (lateralFormalArguments G S upper q R x) 0) * hh w ^ J‖
      ≤ ‖Ef w‖ + ‖(formalTransform S J (lateralFormalArguments G S upper q R x) u -
        formalTransform S J (lateralFormalArguments G S upper q R x) 0) * hh w ^ J‖ :=
        norm_add_le _ _
    _ ≤ ‖u‖ * (Γ * (A₀ + 2 * (CN + 1) * (Kg + 1) * (Ks + 1) + MT) * Q ^ (J + 1) * Zs) +
        ‖u‖ * (8 / r₀ * Q ^ (J + 1) * Zs) := add_le_add hEfn hlast'
    _ ≤ ‖u‖ * (Acoef * Q ^ (J + 1) * Zs) := by
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [hAcoefdef]
        have h0 : 0 ≤ Γ * (Q ^ (J + 1) * Zs) := by positivity
        have e : (Γ * (A₀ + 2 * (CN + 1) * (Kg + 1) * (Ks + 1) + MT + 1) + 8 / r₀) * Q ^ (J + 1) * Zs =
            Γ * (A₀ + 2 * (CN + 1) * (Kg + 1) * (Ks + 1) + MT) * Q ^ (J + 1) * Zs +
              8 / r₀ * Q ^ (J + 1) * Zs + Γ * (Q ^ (J + 1) * Zs) := by ring
        linarith
    _ ≤ ‖u‖ * (K ^ (J + 1) * Zs) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have := mul_le_mul_of_nonneg_right hKJ hZs
        linarith
    _ = ‖u‖ * (K ^ (J + 1) * (J.factorial : ℝ) * ‖x.2.1‖ ^ (-(J : ℝ))) := by
        rw [hZsdef]; ring

end Hilbert16.AdditiveA
