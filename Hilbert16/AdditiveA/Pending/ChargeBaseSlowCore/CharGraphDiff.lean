import Hilbert16.AdditiveA.NeighborCore
import Hilbert16.AdditiveA.NeighborDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.CharPathDefs
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.CharPathGeometry
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.CharPathTransport
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.GraphAnchorWide
import Hilbert16.AdditiveA.Pending.NeighborBox
import Hilbert16.AdditiveA.Pending.NeighborField
import Hilbert16.AdditiveA.Pending.PolygonPrimitive
import Hilbert16.AdditiveA.Pending.PolygonStar
import Hilbert16.AdditiveA.Pending.ProfilesAgree
import Hilbert16.AdditiveA.Pending.SlopeAnalytic
import Hilbert16.AdditiveA.Pending.TransformCurve
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAEquation
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAFieldValue
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALinearSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAStateSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveExtendedPolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # The graphs of two outer moduli along a characteristic path -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Metric Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators Topology

private lemma path_loss_le {C factor R₁ ℓ m : ℝ} (hC : 0 ≤ C) (hfactor : 8 < factor)
    (hR₁ : 0 ≤ R₁) (hm1 : 1 ≤ m) (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ 3 * (factor + 2) * R₁) :
    Real.exp (400 * C) * (1 + ℓ / m) ^ (96 * C) ≤
      Real.exp (400 * C) * (3 * (factor + 2) + 1) ^ (96 * C) * (1 + R₁) ^ (96 * C) := by
  set A := 3 * (factor + 2)
  have hm0 : 0 < m := by linarith
  have hdiv : ℓ / m ≤ A * R₁ := by
    calc ℓ / m ≤ ℓ / 1 := div_le_div_of_nonneg_left hℓ0 zero_lt_one hm1
      _ = ℓ := div_one ℓ
      _ ≤ A * R₁ := hℓ
  have h1 : 1 + ℓ / m ≤ (A + 1) * (1 + R₁) := by
    calc 1 + ℓ / m ≤ 1 + A * R₁ := by linarith
      _ ≤ (A + 1) * (1 + R₁) := by nlinarith
  have hbase_nonneg : 0 ≤ 1 + ℓ / m := by positivity
  have h96C : 0 ≤ 96 * C := by linarith
  have hpow_le : (1 + ℓ / m) ^ (96 * C) ≤ ((A + 1) * (1 + R₁)) ^ (96 * C) :=
    Real.rpow_le_rpow hbase_nonneg h1 h96C
  rw [Real.mul_rpow (by positivity) (by positivity)] at hpow_le
  have hexp_nonneg : 0 ≤ Real.exp (400 * C) := (Real.exp_pos _).le
  calc Real.exp (400 * C) * (1 + ℓ / m) ^ (96 * C)
      ≤ Real.exp (400 * C) * ((A + 1) ^ (96 * C) * (1 + R₁) ^ (96 * C)) :=
        mul_le_mul_of_nonneg_left hpow_le hexp_nonneg
    _ = Real.exp (400 * C) * (A + 1) ^ (96 * C) * (1 + R₁) ^ (96 * C) := by ring

private lemma graph_transport_product_le
    {Kn₀ c₀ P₀ C factor R₁ ℓ m : ℝ} {base_diff : ℝ}
    (hKn₀ : 0 ≤ Kn₀) (hC : 0 ≤ C)
    (hfactor : 8 < factor) (hR₁ : 0 ≤ R₁) (hm1 : 1 ≤ m) (hℓ0 : 0 ≤ ℓ)
    (hℓ : ℓ ≤ 3 * (factor + 2) * R₁)
    (hbase : base_diff ≤ Kn₀ * (1 + R₁) ^ P₀ * Real.exp (-c₀ * R₁)) :
    base_diff * (Real.exp (400 * C) * (1 + ℓ / m) ^ (96 * C)) ≤
      (Kn₀ * Real.exp (400 * C) * (3 * (factor + 2) + 1) ^ (96 * C)) *
        (1 + R₁) ^ (P₀ + 96 * C) * Real.exp (-c₀ * R₁) := by
  have hloss := path_loss_le hC hfactor hR₁ hm1 hℓ0 hℓ
  have hloss0 : 0 ≤ Real.exp (400 * C) * (1 + ℓ / m) ^ (96 * C) := by positivity
  have hrpow_add : (1 + R₁) ^ P₀ * (1 + R₁) ^ (96 * C) = (1 + R₁) ^ (P₀ + 96 * C) := by
    rw [← Real.rpow_add (by linarith)]
  calc base_diff * (Real.exp (400 * C) * (1 + ℓ / m) ^ (96 * C))
      ≤ (Kn₀ * (1 + R₁) ^ P₀ * Real.exp (-c₀ * R₁)) *
          (Real.exp (400 * C) * (3 * (factor + 2) + 1) ^ (96 * C) * (1 + R₁) ^ (96 * C)) :=
        mul_le_mul hbase hloss hloss0 (by positivity)
    _ = (Kn₀ * Real.exp (400 * C) * (3 * (factor + 2) + 1) ^ (96 * C)) *
          ((1 + R₁) ^ P₀ * (1 + R₁) ^ (96 * C)) * Real.exp (-c₀ * R₁) := by ring
    _ = (Kn₀ * Real.exp (400 * C) * (3 * (factor + 2) + 1) ^ (96 * C)) *
          (1 + R₁) ^ (P₀ + 96 * C) * Real.exp (-c₀ * R₁) := by rw [hrpow_add]

private lemma constants_pos {Kn₀ c₀ P₀ C factor : ℝ}
    (hKn₀ : 0 < Kn₀) (hc₀ : 0 < c₀) (hP₀ : 0 < P₀) (hC : 0 ≤ C)
    (hfactor : 8 < factor) :
    0 < Kn₀ * Real.exp (400 * C) * (3 * (factor + 2) + 1) ^ (96 * C) ∧
    0 < c₀ ∧ 0 < P₀ + 96 * C := by
  have hA : 0 < 3 * (factor + 2) + 1 := by linarith
  have hpow : 0 < (3 * (factor + 2) + 1) ^ (96 * C) := Real.rpow_pos_of_pos hA _
  have hexp : 0 < Real.exp (400 * C) := Real.exp_pos _
  refine ⟨by positivity, hc₀, by linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 96) hC]⟩

private lemma charPathLength_nonneg (P : Fin 5 → ℂ) (k : Fin 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ charPathLength P k s := by
  unfold charPathLength
  refine add_nonneg (Finset.sum_nonneg fun j _ => ?_) (mul_nonneg hs.1 (norm_nonneg _))
  split_ifs <;> positivity

/-- The nonlinear equation, minus its diagonal part, is Lipschitz with constant `neighborC / |ζ|`. -/
private lemma equation_diff_bound {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    {upper : Bool} {q R : ℝ} (hq : L.geometry.threshold < q) (hR : 4 * q < R) {z ζ : ℂ}
    {a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (hx : (z, ζ, a) ∈ additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R)
    (hζ : ζ ≠ 0) {y₁ y₂ : ℂ} (h₁ : ‖y₁‖ ≤ S.stateRadius / 2) (h₂ : ‖y₂‖ ≤ S.stateRadius / 2) :
    ‖additiveAEquation L.geometry S upper q R (z, ζ, a) y₁ -
        additiveAEquation L.geometry S upper q R (z, ζ, a) y₂ -
        lateralDiag L upper q R z a ζ * (y₁ - y₂)‖ ≤ neighborC S / ‖ζ‖ * ‖y₁ - y₂‖ := by
  have hfield := (neighbor_field_estimates L hq hR hx).2.1 y₁ y₂ h₁ h₂
  have heq : additiveAEquation L.geometry S upper q R (z, ζ, a) y₁ -
        additiveAEquation L.geometry S upper q R (z, ζ, a) y₂ -
        lateralDiag L upper q R z a ζ * (y₁ - y₂) =
      (additiveAFieldValue L.geometry S upper q R (z, ζ, a) y₁ -
        additiveAFieldValue L.geometry S upper q R (z, ζ, a) y₂) / ζ := by
    simp only [additiveAEquation, lateralDiag]
    field_simp
    ring
  rw [heq, norm_div]
  have hn : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
  rw [div_le_iff₀ hn]
  calc _ ≤ 2 * S.field.bound / S.stateRadius * ‖y₁ - y₂‖ := hfield
    _ = neighborC S / ‖ζ‖ * ‖y₁ - y₂‖ * ‖ζ‖ := by
        rw [neighborC]; field_simp

/-- The zero-data vertex of modulus `R` lies in the extended domain of every outer modulus `R' ≥ R`. -/
private lemma fiberVertex_mem_domain {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    {upper : Bool} {q R R' : ℝ} (hq : L.geometry.threshold < q) (hR : 4 * q < R) (hRR : R ≤ R')
    (hR' : 4 * q < R') :
    fiberVertex L R ∈ L.geometry.domain upper q R' := by
  classical
  have hr : 0 < L.geometry.vertexRadius := L.geometry.vertexRadius_positive
  have hf : 8 < L.geometry.factor := L.geometry.factor_large
  have hq0 : 0 < q := by linarith [L.geometry.threshold_large]
  rcases eq_or_lt_of_le hRR with rfl | hlt
  · unfold fiberVertex AdditiveLateralGeometry.domain additiveExtendedPolygon
    split_ifs with hs
    · exact Or.inr (Metric.mem_ball_self hr)
    · exact Or.inl (Or.inr (by rw [Complex.ofReal_neg]; exact Metric.mem_ball_self hr))
  · have key : ∀ x : ℝ, |x| = L.geometry.factor * R →
        (x : ℂ) ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
          L.geometry.tilt q R' upper := by
      intro x hx
      have hfR : L.geometry.factor * R < L.geometry.factor * R' :=
        mul_lt_mul_of_pos_left hlt (by linarith)
      have hx1 : -L.geometry.factor * R' < x := by
        rw [neg_mul]
        have := neg_abs_le x; linarith
      have hx2 : x < L.geometry.factor * R' := by
        have := le_abs_self x; linarith
      have hslope : 0 < L.geometry.slope * (L.geometry.factor * R' - L.geometry.factor * R) := by
        apply mul_pos (by linarith [L.geometry.slope_large])
        linarith
      have hob : L.geometry.obstacle * q < L.geometry.tilt * (L.geometry.factor * R) := by
        have h1 : L.geometry.obstacle * q < L.geometry.tilt * q := by
          have := L.geometry.obstacle_small
          have := L.geometry.tilt_positive
          nlinarith
        have h2 : L.geometry.tilt * q ≤ L.geometry.tilt * (L.geometry.factor * R) := by
          have := L.geometry.tilt_positive
          have : q ≤ L.geometry.factor * R := by nlinarith
          nlinarith
        linarith
      simp only [additivePolygon, Set.mem_setOf_eq, Complex.ofReal_re, Complex.ofReal_im,
        abs_zero, hx, neg_zero, ite_self]
      refine ⟨hx1, hx2, hslope, ?_⟩
      linarith
    unfold fiberVertex AdditiveLateralGeometry.domain additiveExtendedPolygon
    refine Or.inl (Or.inl ?_)
    have hfR0 : 0 < L.geometry.factor * R := mul_pos (by linarith) (by linarith)
    split_ifs with hs
    · apply key
      rw [abs_of_pos hfR0]
    · apply key
      rw [abs_neg, abs_of_pos hfR0]

private lemma charPathPoint_zero' (P : Fin 5 → ℂ) (j : Fin 4) :
    charPathPoint P j 0 = P j.castSucc := by
  simp [charPathPoint]

private lemma charPathPoint_one' (P : Fin 5 → ℂ) (j : Fin 4) :
    charPathPoint P j 1 = P j.succ := by
  simp [charPathPoint]

/-- Along one segment, the increment of a primitive is the integral of its derivative. -/
private lemma seg_ftc {F f : ℂ → ℂ} {V : Set ℂ} {P : Fin 5 → ℂ} (j : Fin 4) {t₁ : ℝ}
    (hV : ∀ t ∈ uIcc (0 : ℝ) t₁, charPathPoint P j t ∈ V)
    (hF : ∀ ζ ∈ V, HasDerivAt F (f ζ) ζ) (hf : ContinuousOn f V) :
    ∫ t in (0 : ℝ)..t₁, f (charPathPoint P j t) * (P j.succ - P j.castSucc) =
      F (charPathPoint P j t₁) - F (charPathPoint P j 0) := by
  have hlin : ∀ t : ℝ, HasDerivAt (fun t : ℝ => charPathPoint P j t) (P j.succ - P j.castSucc) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    have h2 := (h1.mul_const (P j.succ - P j.castSucc)).const_add (P j.castSucc)
    simpa [charPathPoint] using h2
  have hcomp : ∀ t ∈ uIcc (0 : ℝ) t₁, HasDerivAt (fun t => F (charPathPoint P j t))
      (f (charPathPoint P j t) * (P j.succ - P j.castSucc)) t := by
    intro t ht
    have := (hF _ (hV t ht)).scomp t (hlin t)
    refine this.congr_deriv ?_
    rw [smul_eq_mul, mul_comm]
  have hcont : ContinuousOn (fun t : ℝ => charPathPoint P j t) (uIcc (0 : ℝ) t₁) := by
    unfold charPathPoint
    fun_prop
  have hint : IntervalIntegrable
      (fun t => f (charPathPoint P j t) * (P j.succ - P j.castSucc)) volume 0 t₁ := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul _ continuousOn_const
    refine hf.comp hcont ?_
    intro t ht
    exact hV t ht
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp hint]

/-- The increment of a primitive along the path is the path integral of its derivative. -/
private lemma ftc_path_gen {F f : ℂ → ℂ} {V : Set ℂ} {P : Fin 5 → ℂ} (k : Fin 4) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1)
    (hV : ∀ (j : Fin 4) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → (j < k ∨ (j = k ∧ t ≤ s)) →
      charPathPoint P j t ∈ V)
    (hF : ∀ ζ ∈ V, HasDerivAt F (f ζ) ζ) (hf : ContinuousOn f V) :
    F (charPathPoint P k s) - F (P 0) = charPathIntegral f P k s := by
  have hu1 : uIcc (0 : ℝ) 1 = Icc 0 1 := Set.uIcc_of_le zero_le_one
  have hus : uIcc (0 : ℝ) s = Icc 0 s := Set.uIcc_of_le hs.1
  have hsegfull : ∀ j : Fin 4, j < k →
      ∫ t in (0 : ℝ)..1, f (charPathPoint P j t) * (P j.succ - P j.castSucc) =
        F (charPathPoint P j 1) - F (charPathPoint P j 0) :=
    fun j hj => seg_ftc j (fun t ht => by rw [hu1] at ht; exact hV j t ht (Or.inl hj)) hF hf
  have hseg : ∫ t in (0 : ℝ)..s, f (charPathPoint P k t) * (P k.succ - P k.castSucc) =
      F (charPathPoint P k s) - F (charPathPoint P k 0) :=
    seg_ftc k (fun t ht => by
      rw [hus] at ht
      exact hV k t ⟨ht.1, ht.2.trans hs.2⟩ (Or.inr ⟨rfl, ht.2⟩)) hF hf
  have hsum : (∑ j : Fin 4, (if j < k then ∫ t in (0 : ℝ)..1,
      f (charPathPoint P j t) * (P j.succ - P j.castSucc) else 0)) =
      ∑ j : Fin 4, (if j < k then (F (charPathPoint P j 1) - F (charPathPoint P j 0)) else 0) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · exact hsegfull j hj
    · rfl
  have htele : ∀ k' : Fin 4, (∑ j : Fin 4, (if j < k' then
      (F (charPathPoint P j 1) - F (charPathPoint P j 0)) else 0)) =
      F (charPathPoint P k' 0) - F (P 0) := by
    intro k'
    have s0 : (Fin.succ (0 : Fin 4) : Fin 5) = 1 := rfl
    have s1 : (Fin.succ (1 : Fin 4) : Fin 5) = 2 := rfl
    have s2 : (Fin.succ (2 : Fin 4) : Fin 5) = 3 := rfl
    have s3 : (Fin.succ (3 : Fin 4) : Fin 5) = 4 := rfl
    have c0 : (Fin.castSucc (0 : Fin 4) : Fin 5) = 0 := rfl
    have c1 : (Fin.castSucc (1 : Fin 4) : Fin 5) = 1 := rfl
    have c2 : (Fin.castSucc (2 : Fin 4) : Fin 5) = 2 := rfl
    have c3 : (Fin.castSucc (3 : Fin 4) : Fin 5) = 3 := rfl
    fin_cases k' <;> simp only [Fin.sum_univ_four, charPathPoint_zero', charPathPoint_one',
      s0, s1, s2, s3, c0, c1, c2, c3] <;> simp <;> ring
  unfold charPathIntegral
  rw [hseg, hsum, htele k]
  ring

/-- The integral up to a point of the last segment is continuous when the integrand is continuous on that segment. -/
private lemma charPathIntegral_three_continuousOn {f : ℂ → ℂ} (γ : Fin 5 → ℂ)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousAt f (charPathPoint γ 3 t)) :
    ContinuousOn (fun s : ℝ => charPathIntegral f γ 3 s) (Icc 0 1) := by
  have hu1 : uIcc (0 : ℝ) 1 = Icc 0 1 := Set.uIcc_of_le zero_le_one
  have hcont : ContinuousOn (fun t : ℝ => f (charPathPoint γ 3 t) *
      (γ (Fin.succ (3 : Fin 4)) - γ (Fin.castSucc (3 : Fin 4)))) (Icc 0 1) := by
    refine ContinuousOn.mul ?_ continuousOn_const
    intro t ht
    have hc : Continuous fun t : ℝ => charPathPoint γ 3 t := by
      unfold charPathPoint; fun_prop
    exact (hA t ht).comp_continuousWithinAt hc.continuousWithinAt
  have hint : IntegrableOn (fun t : ℝ => f (charPathPoint γ 3 t) *
      (γ (Fin.succ (3 : Fin 4)) - γ (Fin.castSucc (3 : Fin 4)))) (uIcc 0 1) volume := by
    rw [hu1]; exact hcont.integrableOn_Icc
  have hprim := intervalIntegral.continuousOn_primitive_interval hint
  rw [hu1] at hprim
  unfold charPathIntegral
  exact continuousOn_const.add hprim

/-- A bound that holds on `[0, 1)` and both sides continuous on `[0, 1]` holds at `1`. -/
private lemma le_of_Ico_of_continuousOn {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    (hle : ∀ t ∈ Ico (0 : ℝ) 1, f t ≤ g t) : f 1 ≤ g 1 := by
  have hsub : nhdsWithin (1 : ℝ) (Ico (0 : ℝ) 1) ≤ nhdsWithin 1 (Icc 0 1) :=
    nhdsWithin_mono _ Ico_subset_Icc_self
  haveI : (nhdsWithin (1 : ℝ) (Ico (0 : ℝ) 1)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp <| by
      rw [closure_Ico (by norm_num : (0 : ℝ) ≠ 1)]
      exact ⟨by norm_num, le_rfl⟩
  have hf1 := (hf.continuousWithinAt ⟨by norm_num, le_rfl⟩).tendsto.mono_left hsub
  have hg1 := (hg.continuousWithinAt ⟨by norm_num, le_rfl⟩).tendsto.mono_left hsub
  have hfg : f ≤ᶠ[nhdsWithin (1 : ℝ) (Ico (0 : ℝ) 1)] g := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hle t ht
  exact le_of_tendsto_of_tendsto hf1 hg1 hfg

set_option maxHeartbeats 8000000 in
/-- Along the path of `exists_charPath` (before its final point) the graphs of outer moduli `R₁ ≤ R₂ ≤ 16 R₁` differ by
`e^{-c R₁}` with a fixed polynomial loss.
Proof sketch: set up the difference `δ := graph_{R₁} - graph_{R₂}` on the polygon of `R₁` exactly as in `neighbor_graph_complex`
(NeighborComplex.lean: the diagonal coefficient `μ' = sign (1 + Z)`, `Z` the last lateral profile, its polygon primitive
`exists_polygon_primitive`, `‖δ' - μ' δ‖ ≤ C/‖ζ‖ ‖δ‖` from `neighbor_field_estimates`, `C := neighborC S`). At `w`:
`lateral_graph_anchor_wide`. Transport with `charPath_transport` (`m := ‖w‖`, `V` the polygon): `‖δ ζ‖ ≤ ‖δ w‖ e^{Re (μ ζ - μ w)} Γ`, and
`μ ζ - μ w = charPathIntegral (lateralDiag …) P k s` (fundamental theorem of calculus along each segment, `intervalIntegral.integral_eq_sub_of_hasDerivAt`,
`μ' = lateralDiag` on the polygon);
`Γ = e^{400 C} (1 + ℓ/‖w‖)^{96 C} ≤ e^{400 C} (1 + 3 (factor+2) R₁ / 1)^{96 C}` (`‖w‖ = 2 ‖z‖ > q₀ > 1`). Real part:
`Re (μ ζ - μ w) = sign Re (ζ - w) + Re ∫ sign Z ≤ -ℓ/4 + ℓ · (‖a_last‖ ‖w‖/2)/(‖w‖/3) ≤ -ℓ/4 + 3ℓ/128 ≤ 0`
(`Z(ζ) = a_last (w/2)/ζ` on the principal side, `lateral_logarithm_eq_log`; integrate along the segments with the mean value
inequality). At the final point (`k = 3`, `s = 1`, the fiber vertex `P 4 = fiberVertex L R₁`, outside the polygon but in the extended domain of
both outer moduli) pass to the limit `s → 1⁻`: both graphs are
analytic on the extended domain (vertex disk), the integral is continuous in `s` (`intervalIntegral.continuousOn_primitive_interval`).
Source: `06-additive.tex:696–726`. -/
theorem charPath_graphDiff {S : AdditiveASpec} (L : AdditiveALateralLinearization S) :
    ∃ Kn c P' : ℝ, 0 < Kn ∧ 0 < c ∧ 0 < P' ∧
      ∀ (upper : Bool) (q₀ R₁ R₂ : ℝ) (w : ℂ) (a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))
        (P : Fin 5 → ℂ),
      L.geometry.threshold < q₀ → 4 * q₀ < R₁ → R₁ ≤ R₂ → R₂ ≤ 16 * R₁ →
      w / 2 ∈ L.geometry.innerRoom upper q₀ R₁ →
      w ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle L.geometry.tilt q₀ R₁ upper →
      0 < w.re → ‖w‖ ≤ R₁ → -(L.geometry.tilt / 64 * w.re) < (if upper then w.im else -w.im) →
      ‖a (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count))‖ ≤ 1 / 64 →
      a ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius L.parameterRadius R₂ →
      P 0 = w → P 4 = fiberVertex L R₁ →
      (∀ (k : Fin 4) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
        ((k : ℕ) < 3 ∨ s < 1 →
          charPathPoint P k s ∈ additivePolygon L.geometry.factor L.geometry.slope L.geometry.obstacle
            L.geometry.tilt q₀ R₁ upper) ∧
        ‖w‖ / 3 ≤ ‖charPathPoint P k s‖ ∧ charPathLength P k s / 24 ≤ ‖charPathPoint P k s‖ ∧
        S.sign * (charPathPoint P k s - w).re ≤ -(charPathLength P k s / 4) ∧
        charPathLength P k s ≤ 3 * (L.geometry.factor + 2) * R₁) →
      ∀ (k : Fin 4) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
        ‖L.graph upper q₀ R₁ (w / 2, charPathPoint P k s, a) - L.graph upper q₀ R₂ (w / 2, charPathPoint P k s, a)‖ ≤
          Kn * (1 + R₁) ^ P' * Real.exp (-c * R₁) *
            Real.exp (charPathIntegral (lateralDiag L upper q₀ R₁ (w / 2) a) P k s).re := by
  obtain ⟨Kn₀, c₀, P₀, hKn₀, hc₀, hP₀, hbase⟩ := lateral_graph_anchor_wide L
  set C := neighborC S
  set factor := L.geometry.factor
  have hpos := constants_pos hKn₀ hc₀ hP₀ (neighborC_nonneg S) L.geometry.factor_large
  refine ⟨Kn₀ * Real.exp (400 * C) * (3 * (factor + 2) + 1) ^ (96 * C),
    c₀, P₀ + 96 * C,
    hpos.1, hpos.2.1, hpos.2.2, ?_⟩
  intro upper q₀ R₁ R₂ w a P hq hR hRR hR₂ hz hw hre hwR _hang _ha hbox hP0 hP4 hpath
  have hC0 : 0 ≤ C := neighborC_nonneg S
  have hq1 : 1 < q₀ := lt_trans L.geometry.threshold_large hq
  have hq0 : 0 < q₀ := by linarith
  have hR₁0 : 0 ≤ R₁ := by linarith
  have hR1 : 1 ≤ R₁ := by linarith
  have hR2 : 4 * q₀ < R₂ := by linarith
  have hw_norm : 1 ≤ ‖w‖ := by
    have hroom : q₀ / 2 < ‖w / 2‖ := hz.2.1
    have hhalf : ‖w / 2‖ = ‖w‖ / 2 := by
      rw [norm_div]
      norm_num
    linarith
  have hm : 0 < ‖w‖ := by linarith
  have hbase_w : ‖L.graph upper q₀ R₁ (w / 2, w, a) - L.graph upper q₀ R₂ (w / 2, w, a)‖ ≤
      Kn₀ * (1 + R₁) ^ P₀ * Real.exp (-c₀ * R₁) :=
    hbase upper q₀ R₁ R₂ (w / 2) w a hq hR hRR hR₂ hz hw hre hwR hbox
  set G := L.geometry
  set U := additivePolygon G.factor G.slope G.obstacle G.tilt q₀ R₁ upper
  obtain ⟨-, -, -, h0, hmono⟩ := polygon_facts G upper hq0 hR
  have hUR2 : U ⊆ additivePolygon G.factor G.slope G.obstacle G.tilt q₀ R₂ upper := hmono R₂ hRR
  obtain ⟨hboxsub, -⟩ :=
    neighbor_box_facts S L.profileRadius_positive L.parameterRadius_positive hR1 hRR
  have hbox1 : a ∈ radialProfileBox S.slow (complexify S.parameterCenter) L.profileRadius
      L.parameterRadius R₁ := hboxsub hbox
  have hz2 : w / 2 ∈ G.innerRoom upper q₀ R₂ := ⟨hUR2 hz.1, hz.2.1, hz.2.2⟩
  have hdom1 : ∀ ζ ∈ U, (w / 2, ζ, a) ∈
      additiveAParameterDomain G S L.profileRadius L.parameterRadius upper q₀ R₁ :=
    fun ζ hζ => ⟨hz, mem_union_left _ (mem_union_left _ hζ), hbox1⟩
  have hdom2 : ∀ ζ ∈ U, (w / 2, ζ, a) ∈
      additiveAParameterDomain G S L.profileRadius L.parameterRadius upper q₀ R₂ :=
    fun ζ hζ => ⟨hz2, mem_union_left _ (mem_union_left _ (hUR2 hζ)), hbox⟩
  have hvdom1 : (w / 2, fiberVertex L R₁, a) ∈
      additiveAParameterDomain G S L.profileRadius L.parameterRadius upper q₀ R₁ :=
    ⟨hz, fiberVertex_mem_domain L hq hR le_rfl hR, hbox1⟩
  have hvdom2 : (w / 2, fiberVertex L R₁, a) ∈
      additiveAParameterDomain G S L.profileRadius L.parameterRadius upper q₀ R₂ :=
    ⟨hz2, fiberVertex_mem_domain L hq hR hRR hR2, hbox⟩
  set diag : ℂ → ℂ := lateralDiag L upper q₀ R₁ (w / 2) a with hdiag
  have hPan : AnalyticOnNhd ℂ (fun ζ : ℂ => ((w / 2, ζ, a) : AdditiveLateralPoint S)) U :=
    analyticOnNhd_const.prod (analyticOnNhd_id.prod analyticOnNhd_const)
  have hdiagAn : AnalyticOnNhd ℂ diag U := by
    rw [hdiag]
    have hZ := ((slope_entry_analytic L (upper := upper) hq hR).2.2 (Fin.last S.slow.count)).comp
      hPan (fun ζ hζ => hdom1 ζ hζ)
    exact analyticOnNhd_const.mul (analyticOnNhd_const.add hZ)
  have hdiagCont : ContinuousOn diag U := hdiagAn.continuousOn
  obtain ⟨μ, hμ⟩ := exists_polygon_primitive G upper hq0 hR hdiagAn
  set v₁ : ℂ → ℂ := fun ζ => L.graph upper q₀ R₁ (w / 2, ζ, a) with hv₁
  set v₂ : ℂ → ℂ := fun ζ => L.graph upper q₀ R₂ (w / 2, ζ, a) with hv₂
  set E : ℂ → ℂ → ℂ := fun ζ y => additiveAEquation G S upper q₀ R₁ (w / 2, ζ, a) y with hE
  have hagree : ∀ ζ ∈ U,
      lateralSlowProfiles G S.slow upper q₀ R₁ (w / 2, ζ, a) =
        lateralSlowProfiles G S.slow upper q₀ R₂ (w / 2, ζ, a) ∧
      additiveAFieldValue G S upper q₀ R₁ (w / 2, ζ, a) =
        additiveAFieldValue G S upper q₀ R₂ (w / 2, ζ, a) ∧
      additiveAEquation G S upper q₀ R₁ (w / 2, ζ, a) =
        additiveAEquation G S upper q₀ R₂ (w / 2, ζ, a) ∧
      additiveAStateSlope G S upper q₀ R₁ (w / 2, ζ, a) =
        additiveAStateSlope G S upper q₀ R₂ (w / 2, ζ, a) ∧
      additiveALinearSlope G S upper q₀ R₁ (w / 2, ζ, a) =
        additiveALinearSlope G S upper q₀ R₂ (w / 2, ζ, a) :=
    fun ζ hζ => lateral_profiles_agree G S upper hq hR hRR (x := (w / 2, ζ, a)) hz.1 hζ
  have hv₁d : ∀ ζ ∈ U, HasDerivAt v₁ (E ζ (v₁ ζ)) ζ :=
    fun ζ hζ => by simpa [hv₁, hE] using L.graph_equation upper q₀ R₁ (w / 2, ζ, a) hq hR (hdom1 ζ hζ)
  have hv₂d : ∀ ζ ∈ U, HasDerivAt v₂ (E ζ (v₂ ζ)) ζ := by
    intro ζ hζ
    have h2 := L.graph_equation upper q₀ R₂ (w / 2, ζ, a) hq hR2 (hdom2 ζ hζ)
    simp only [hv₂, hE]
    rw [(hagree ζ hζ).2.2.1]
    exact h2
  have hhalf : L.stateRadius / 16 ≤ S.stateRadius / 2 := by
    have hLs : L.stateRadius * 4 < S.stateRadius := by
      have h := L.stateRadius_small
      rwa [lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)] at h
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 16) (by norm_num : (0 : ℝ) < 2)]
    nlinarith [hLs, S.stateRadius_positive]
  have hv₁s : ∀ ζ ∈ U, ‖v₁ ζ‖ ≤ L.stateRadius / 16 :=
    fun ζ hζ => by simpa [hv₁] using L.graph_small upper q₀ R₁ (w / 2, ζ, a) hq hR (hdom1 ζ hζ)
  have hv₂s : ∀ ζ ∈ U, ‖v₂ ζ‖ ≤ L.stateRadius / 16 :=
    fun ζ hζ => by simpa [hv₂] using L.graph_small upper q₀ R₂ (w / 2, ζ, a) hq hR2 (hdom2 ζ hζ)
  set δ : ℂ → ℂ := fun ζ => v₁ ζ - v₂ ζ with hδ
  set δ' : ℂ → ℂ := fun ζ => E ζ (v₁ ζ) - E ζ (v₂ ζ)
  have hδd : ∀ ζ ∈ U, HasDerivAt δ (δ' ζ) ζ :=
    fun ζ hζ => (hv₁d ζ hζ).sub (hv₂d ζ hζ)
  have hδle : ∀ ζ ∈ U, ‖δ' ζ - diag ζ * δ ζ‖ ≤ C / ‖ζ‖ * ‖δ ζ‖ := by
    intro ζ hζ
    have hζ0 : ζ ≠ 0 := fun hzero => h0 (hzero ▸ hζ)
    simpa only [δ', hE, hdiag, hδ] using
      equation_diff_bound L hq hR (hdom1 ζ hζ) hζ0 ((hv₁s ζ hζ).trans hhalf) ((hv₂s ζ hζ).trans hhalf)
  have hVin : ∀ (k : Fin 4) (s : ℝ), s ∈ Icc (0 : ℝ) 1 → ((k : ℕ) < 3 ∨ s < 1) →
      charPathPoint P k s ∈ U :=
    fun k s hs hks => (hpath k s hs).1 hks
  have hlow : ∀ (k : Fin 4) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      ‖w‖ / 3 ≤ ‖charPathPoint P k s‖ ∧ charPathLength P k s / 24 ≤ ‖charPathPoint P k s‖ :=
    fun k s hs => ⟨(hpath k s hs).2.1, (hpath k s hs).2.2.1⟩
  have hbaseδ : ‖δ w‖ ≤ Kn₀ * (1 + R₁) ^ P₀ * Real.exp (-c₀ * R₁) := by
    simpa [hδ, hv₁, hv₂] using hbase_w
  set B : ℝ := (Kn₀ * Real.exp (400 * C) * (3 * (factor + 2) + 1) ^ (96 * C)) *
    (1 + R₁) ^ (P₀ + 96 * C) * Real.exp (-c₀ * R₁)
  have hinter : ∀ (k : Fin 4) {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → ((k : ℕ) < 3 ∨ s < 1) →
      ‖δ (charPathPoint P k s)‖ ≤ B * Real.exp (charPathIntegral diag P k s).re := by
    intro k s hs hks
    have hpt := charPath_transport hC0 hμ hm hVin hlow k hs hks
    have hgrow := (hpt.2 δ δ' hδd hδle).1
    have hVftc : ∀ (j : Fin 4) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → (j < k ∨ (j = k ∧ t ≤ s)) →
        charPathPoint P j t ∈ U := by
      intro j t ht hjt
      have hopen : (j : ℕ) < 3 ∨ t < 1 := by
        rcases hjt with hjk | ⟨rfl, hts⟩
        · left
          have hjv : (j : ℕ) < (k : ℕ) := by exact_mod_cast hjk
          have hkv : (k : ℕ) < 4 := k.isLt
          omega
        · rcases hks with hk | hslt
          · left
            exact_mod_cast hk
          · right
            exact lt_of_le_of_lt hts hslt
      exact hVin j t ht hopen
    have hftc := ftc_path_gen k hs hVftc hμ hdiagCont
    rw [hP0] at hgrow hftc
    rw [hftc] at hgrow
    have hloss := graph_transport_product_le (le_of_lt hKn₀) hC0 L.geometry.factor_large hR₁0
      hw_norm (charPathLength_nonneg P k hs) ((hpath k s hs).2.2.2.2) hbaseδ
    calc ‖δ (charPathPoint P k s)‖
        ≤ ‖δ w‖ * Real.exp (charPathIntegral diag P k s).re *
            (Real.exp (400 * C) * (1 + charPathLength P k s / ‖w‖) ^ (96 * C)) := hgrow
      _ = (‖δ w‖ * (Real.exp (400 * C) * (1 + charPathLength P k s / ‖w‖) ^ (96 * C))) *
            Real.exp (charPathIntegral diag P k s).re := by ring
      _ ≤ B * Real.exp (charPathIntegral diag P k s).re := by
          have hexp : 0 ≤ Real.exp (charPathIntegral diag P k s).re := (Real.exp_pos _).le
          simpa [B] using mul_le_mul_of_nonneg_right hloss hexp
  have hpt1 : charPathPoint P 3 1 = fiberVertex L R₁ := by
    rw [charPathPoint_one']
    have hs : (Fin.succ (3 : Fin 4) : Fin 5) = 4 := rfl
    rw [hs]
    exact hP4
  have hdomSeg1 : ∀ t ∈ Icc (0 : ℝ) 1, (w / 2, charPathPoint P 3 t, a) ∈
      additiveAParameterDomain G S L.profileRadius L.parameterRadius upper q₀ R₁ := by
    intro t ht
    by_cases ht1 : t < 1
    · exact hdom1 _ (hVin 3 t ht (Or.inr ht1))
    · have ht' : t = 1 := le_antisymm ht.2 (not_lt.mp ht1)
      subst ht'
      rw [hpt1]
      exact hvdom1
  have hdomSeg2 : ∀ t ∈ Icc (0 : ℝ) 1, (w / 2, charPathPoint P 3 t, a) ∈
      additiveAParameterDomain G S L.profileRadius L.parameterRadius upper q₀ R₂ := by
    intro t ht
    by_cases ht1 : t < 1
    · exact hdom2 _ (hVin 3 t ht (Or.inr ht1))
    · have ht' : t = 1 := le_antisymm ht.2 (not_lt.mp ht1)
      subst ht'
      rw [hpt1]
      exact hvdom2
  have hgraphCont {R : ℝ} (hR4 : 4 * q₀ < R)
      (hdom : ∀ t ∈ Icc (0 : ℝ) 1, (w / 2, charPathPoint P 3 t, a) ∈
        additiveAParameterDomain G S L.profileRadius L.parameterRadius upper q₀ R) :
      ContinuousOn (fun t : ℝ => L.graph upper q₀ R (w / 2, charPathPoint P 3 t, a)) (Icc 0 1) := by
    have hpathC : ContinuousOn (fun t : ℝ => charPathPoint P 3 t) (Icc (0 : ℝ) 1) := by
      unfold charPathPoint
      fun_prop
    have hφ : ContinuousOn (fun t : ℝ => ((w / 2, charPathPoint P 3 t, a) : AdditiveLateralPoint S))
        (Icc (0 : ℝ) 1) :=
      continuousOn_const.prodMk (hpathC.prodMk continuousOn_const)
    exact ContinuousOn.comp' ((L.graph_analytic upper q₀ R hq hR4).continuousOn) hφ
      (fun t ht => hdom t ht)
  have hdiagC : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousAt diag (charPathPoint P 3 t) := by
    intro t ht
    let φ : ℂ → AdditiveLateralPoint S := fun ζ => (w / 2, ζ, a)
    let prof : ℂ → ℂ := fun ζ =>
      lateralSlowProfiles L.geometry S.slow upper q₀ R₁ (φ ζ) (Fin.last S.slow.count)
    have hprof : ContinuousAt
        (fun x => lateralSlowProfiles L.geometry S.slow upper q₀ R₁ x (Fin.last S.slow.count))
        (φ (charPathPoint P 3 t)) :=
      ((slope_entry_analytic L (upper := upper) hq hR).2.2 (Fin.last S.slow.count)
        (φ (charPathPoint P 3 t)) (hdomSeg1 t ht)).continuousAt
    have hφ : ContinuousAt φ (charPathPoint P 3 t) :=
      continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)
    have hZ : ContinuousAt prof (charPathPoint P 3 t) :=
      ContinuousAt.comp (f := φ) hprof hφ
    have hone : ContinuousAt (fun _ : ℂ => (1 : ℂ)) (charPathPoint P 3 t) := continuousAt_const
    have hadd : ContinuousAt (fun ζ => (1 : ℂ) + prof ζ) (charPathPoint P 3 t) := by
      refine ContinuousAt.congr (f := (fun _ : ℂ => (1 : ℂ)) + prof) (hone.add hZ) ?_
      filter_upwards with ζ
      rw [Pi.add_apply]
    have hmul : ContinuousAt (fun ζ => (S.sign : ℂ) * ((1 : ℂ) + prof ζ))
        (charPathPoint P 3 t) :=
      hadd.const_mul (S.sign : ℂ)
    rw [hdiag]
    refine ContinuousAt.congr (f := fun ζ => (S.sign : ℂ) * ((1 : ℂ) + prof ζ)) hmul ?_
    filter_upwards with ζ
    unfold lateralDiag
    rfl
  have hδcont : ContinuousOn (fun t : ℝ => ‖δ (charPathPoint P 3 t)‖) (Icc 0 1) := by
    have hc1 := hgraphCont hR hdomSeg1
    have hc2 := hgraphCont hR2 hdomSeg2
    have hcδ : ContinuousOn (fun t : ℝ => δ (charPathPoint P 3 t)) (Icc 0 1) := by
      refine (hc1.sub hc2).congr ?_
      intro t _
      simp [hδ, hv₁, hv₂, Pi.sub_apply]
    exact hcδ.norm
  have hIcont : ContinuousOn (fun t : ℝ => charPathIntegral diag P 3 t) (Icc 0 1) :=
    charPathIntegral_three_continuousOn P hdiagC
  have hrhs : ContinuousOn (fun t : ℝ => B * Real.exp (charPathIntegral diag P 3 t).re) (Icc 0 1) :=
    continuousOn_const.mul
      (Real.continuous_exp.comp_continuousOn (Complex.continuous_re.comp_continuousOn hIcont))
  intro k s hs
  by_cases hks : (k : ℕ) < 3 ∨ s < 1
  · simpa [hδ, hv₁, hv₂, hdiag, B] using hinter k hs hks
  · have hk3 : k = 3 := by
      push Not at hks
      have hkval : (k : ℕ) = 3 := by
        have hkge : 3 ≤ (k : ℕ) := by omega
        have hklt : (k : ℕ) < 4 := k.isLt
        omega
      ext
      exact hkval
    have hs1 : s = 1 := by
      push Not at hks
      exact le_antisymm hs.2 hks.2
    subst hk3
    subst hs1
    have hle := le_of_Ico_of_continuousOn hδcont hrhs (fun t ht =>
      hinter 3 ⟨ht.1, ht.2.le⟩ (Or.inr ht.2))
    simpa [hδ, hv₁, hv₂, hdiag, B] using hle

end Hilbert16.AdditiveA
