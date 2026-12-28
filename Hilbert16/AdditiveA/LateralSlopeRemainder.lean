import Hilbert16.AdditiveA.FormalGraph
import Hilbert16.AdditiveA.FormalLateral
import Hilbert16.AdditiveA.LateralGraphRemainder
import Hilbert16.AdditiveA.Pending.LateralFormalRoom
import Hilbert16.AdditiveA.Pending.ResidualBound
import Hilbert16.AdditiveA.Pending.SlopeLipschitz
import Hilbert16.AdditiveA.Pending.SlopeResidualBound
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAFieldValue
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveASlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAStateSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowPartial
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.LateralFormalArguments
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Optimal truncation error of the actual state slope

The state slope of the field at the actual graph differs from its value at the
formal graph truncation by the Lipschitz constant of the slope times the graph
error, and the slope along the formal truncation agrees with the slope
truncation to order `J` in `h = 1 / w`.
Source: `06-additive.tex:562–664`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem additiveAStateSlope_eq_formalStateSlope (G : AdditiveLateralGeometry) (S : AdditiveASpec)
    (upper : Bool) (q R : ℝ) (x : AdditiveLateralPoint S) (v : ℂ) :
    additiveAStateSlope G S upper q R x v =
      formalStateSlope S (lateralFormalArguments G S upper q R x) v := by
  unfold additiveAStateSlope formalStateSlope
  congr 1
  funext v'
  exact additiveAFieldValue_eq_formalField G S upper q R x v'

set_option maxHeartbeats 4000000 in
/-- Optimal truncation error of the actual state slope at padded lateral
points. Source: `06-additive.tex:562–664`. -/
theorem lateral_slope_remainder {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    {ε p : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ (upper : Bool) (q R : ℝ) (x : AdditiveLateralPoint S) (J : ℕ),
      L.geometry.threshold < q → 4 * q < R → x ∈ lateralCore L ε p upper q R → 1 ≤ J →
      (J : ℝ) ≤ c * ‖x.2.1‖ →
      ‖additiveAStateSlope L.geometry S upper q R x (L.graph upper q R x) -
          additiveASlowPartial L (formalCoeffs S) .slope J upper q R x‖ ≤
        K ^ (J + 1) * (J.factorial : ℝ) * ‖x.2.1‖ ^ (-(J : ℝ)) := by
  classical
  set G := L.geometry with hG
  set ρ₀ := min S.profileRadius (1 / 2) with hρ₀def
  set η₀ := S.parameterRadius with hη₀def
  have hSρ := S.profileRadius_positive
  have hρ₀ : 0 < ρ₀ := lt_min hSρ (by norm_num)
  have hρS : ρ₀ ≤ S.profileRadius := min_le_left _ _
  have hρ1 : ρ₀ ≤ 1 / 2 := min_le_right _ _
  have hη₀ : 0 < η₀ := S.parameterRadius_positive
  obtain ⟨Kg, cg, hKg, hcg, hgraph⟩ := lateral_graph_remainder L hε0 hε hp0 hp
  obtain ⟨M, ch, hM, hch, hres⟩ := formal_graph_residual_bound S hρ₀ hρS hρ1 hη₀ le_rfl
  obtain ⟨Ms, cs, hMs, hcs, hsres⟩ := formal_slope_residual_bound S hρ₀ hρS hρ1 hη₀ le_rfl
  have hSr : 0 < S.stateRadius := S.stateRadius_positive
  set Ls := 16 * S.field.bound / S.stateRadius ^ 2 with hLsdef
  have hLs : 0 ≤ Ls := by have := S.field.bound_positive; positivity
  set Dc := Real.exp 1 / cs + 1 with hDcdef
  have hDc1 : 1 ≤ Dc := by
    rw [hDcdef]
    have : 0 ≤ Real.exp 1 / cs := by positivity
    linarith
  set A := Ls + Ms + 1 with hAdef
  have hA1 : 1 ≤ A := by rw [hAdef]; linarith
  set K := 2 * A * (Kg + 1) * Dc with hKdef
  set c := min (min cg ch) cs with hcdef
  have hc : 0 < c := lt_min (lt_min hcg hch) hcs
  refine ⟨K, c, by positivity, hc, ?_⟩
  intro upper q R x J hq hR hx hJ hJc
  have hx' := hx
  obtain ⟨hz, hwU, hball, ha⟩ := hx
  set w := x.2.1 with hwdef
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hwpos : 0 < ‖w‖ := by
    by_contra h
    push_neg at h
    have : c * ‖w‖ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le h
    linarith
  have hwdom : w ∈ G.domain upper q R := Set.mem_union_left _ (Set.mem_union_left _ hwU)
  obtain ⟨hdom, hroom⟩ := lateral_formal_room L hε0 (by linarith) hq hR (x := x) hz hwdom ha
  set X := lateralFormalArguments G S upper q R x with hXdef
  have hXroom : X ∈ formalRoom S (ρ₀ / 2) η₀ := by
    refine formalRoom_mono₂ S ?_ ?_ hroom
    · have : min S.profileRadius (1 / 4) ≤ ρ₀ := min_le_min le_rfl (by norm_num)
      have hm0 : 0 ≤ min S.profileRadius (1 / 4) := le_min hSρ.le (by norm_num)
      nlinarith
    · have := L.parameterRadius_small
      have := L.parameterRadius_positive
      rw [hη₀def]; nlinarith
  set h := Complex.exp (-G.logarithm upper q R w) with hhdef
  have hhinv : h = w⁻¹ := by
    rw [hhdef, Complex.exp_neg, G.exponential upper q R w hq hR hwdom]
  have hhn : ‖h‖ = ‖w‖⁻¹ := by rw [hhinv, norm_inv]
  have hc1 : c ≤ cg := (min_le_left _ _).trans (min_le_left _ _)
  have hc2 : c ≤ ch := (min_le_left _ _).trans (min_le_right _ _)
  have hc3 : c ≤ cs := min_le_right _ _
  have hhJ : ∀ c' : ℝ, 0 < c' → c ≤ c' → ‖h‖ ≤ c' / J := by
    intro c' hc' hcc'
    rw [hhn, inv_le_comm₀ hwpos (by positivity), inv_div, div_le_iff₀ hc']
    have := hJc.trans (mul_le_mul_of_nonneg_right hcc' hwpos.le)
    linarith
  obtain ⟨hPs, -⟩ := hres J hJ X hXroom h (hhJ ch hch hc2)
  have hsr := hsres J hJ X hXroom h (hhJ cs hcs hc3)
  have hg := hgraph upper q R x J hq hR hx' hJ (hJc.trans (mul_le_mul_of_nonneg_right hc1 hwpos.le))
  -- the two truncations in formal form
  have hPg : additiveASlowPartial L (formalCoeffs S) .graph J upper q R x =
      formalGraphTrunc S J X h := by
    simp only [additiveASlowPartial, formalGraphTrunc, formalCoeffs, hhdef, hXdef]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hPs' : additiveASlowPartial L (formalCoeffs S) .slope J upper q R x =
      ∑ j ∈ Finset.range J, formalSlope S j X * h ^ j := by
    simp only [additiveASlowPartial, formalCoeffs, hhdef, hXdef]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hPs', additiveAStateSlope_eq_formalStateSlope]
  rw [hPg] at hg
  -- Lipschitz part
  have hvs : ‖L.graph upper q R x‖ ≤ S.stateRadius / 4 := by
    have h1 := L.graph_small upper q R x hq hR hdom
    have h2 := L.stateRadius_small
    linarith
  have hlip := neighbor_slope_lipschitz L hq hR hdom (L.graph upper q R x)
    (formalGraphTrunc S J X h) hvs (by linarith)
  rw [additiveAStateSlope_eq_formalStateSlope, additiveAStateSlope_eq_formalStateSlope] at hlip
  have hwJ : ‖w‖ ^ (-(J : ℝ)) = (‖w‖ ^ J)⁻¹ := by
    rw [Real.rpow_neg hwpos.le, Real.rpow_natCast]
  have hfacJ : (J : ℝ) ^ J ≤ Real.exp 1 ^ J * (J.factorial : ℝ) := by
    have h := Real.pow_div_factorial_le_exp (x := (J : ℝ)) (Nat.cast_nonneg J) J
    rw [div_le_iff₀ (by positivity)] at h
    calc (J : ℝ) ^ J ≤ Real.exp J * (J.factorial : ℝ) := h
      _ = Real.exp 1 ^ J * (J.factorial : ℝ) := by rw [← Real.exp_nat_mul]; ring_nf
  have hT2 : Ms * (J * ‖h‖ / cs) ^ J ≤ A * Dc ^ (J + 1) * (J.factorial : ℝ) * ‖w‖ ^ (-(J : ℝ)) := by
    rw [hhn, hwJ]
    have e : ((J : ℝ) * ‖w‖⁻¹ / cs) ^ J = (1 / cs) ^ J * (J : ℝ) ^ J * (‖w‖ ^ J)⁻¹ := by
      rw [div_pow, mul_pow, inv_pow, div_pow]; ring
    rw [e]
    have hDJ : (1 / cs) ^ J * Real.exp 1 ^ J ≤ Dc ^ (J + 1) := by
      rw [← mul_pow]
      calc (1 / cs * Real.exp 1) ^ J ≤ Dc ^ J := by
            refine pow_le_pow_left₀ (by positivity) ?_ J
            rw [hDcdef]; rw [one_div_mul_eq_div]; linarith
        _ ≤ Dc ^ (J + 1) := pow_le_pow_right₀ hDc1 (by omega)
    have hMA : Ms ≤ A := by rw [hAdef]; linarith
    calc Ms * ((1 / cs) ^ J * (J : ℝ) ^ J * (‖w‖ ^ J)⁻¹)
        ≤ A * ((1 / cs) ^ J * (Real.exp 1 ^ J * (J.factorial : ℝ)) * (‖w‖ ^ J)⁻¹) := by gcongr
      _ = A * ((1 / cs) ^ J * Real.exp 1 ^ J) * (J.factorial : ℝ) * (‖w‖ ^ J)⁻¹ := by ring
      _ ≤ A * Dc ^ (J + 1) * (J.factorial : ℝ) * (‖w‖ ^ J)⁻¹ := by gcongr
  have hT1 : Ls * ‖L.graph upper q R x - formalGraphTrunc S J X h‖ ≤
      A * (Kg + 1) ^ (J + 1) * (J.factorial : ℝ) * ‖w‖ ^ (-(J : ℝ)) := by
    have hKK : Kg ^ (J + 1) ≤ (Kg + 1) ^ (J + 1) := pow_le_pow_left₀ hKg.le (by linarith) _
    have hLA : Ls ≤ A := by rw [hAdef]; linarith
    calc Ls * ‖L.graph upper q R x - formalGraphTrunc S J X h‖
        ≤ A * (Kg ^ (J + 1) * (J.factorial : ℝ) * ‖w‖ ^ (-(J : ℝ))) :=
          mul_le_mul hLA hg (norm_nonneg _) (by linarith)
      _ ≤ A * ((Kg + 1) ^ (J + 1) * (J.factorial : ℝ) * ‖w‖ ^ (-(J : ℝ))) := by gcongr
      _ = A * (Kg + 1) ^ (J + 1) * (J.factorial : ℝ) * ‖w‖ ^ (-(J : ℝ)) := by ring
  have hKJ : A * (Kg + 1) ^ (J + 1) + A * Dc ^ (J + 1) ≤ K ^ (J + 1) := by
    rw [hKdef]
    have h1 : (Kg + 1) ^ (J + 1) ≤ ((Kg + 1) * Dc) ^ (J + 1) := by
      rw [mul_pow]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hDc1)
    have h2 : Dc ^ (J + 1) ≤ ((Kg + 1) * Dc) ^ (J + 1) := by
      rw [mul_pow]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))
    have h3 : 2 * A ≤ (2 * A) ^ (J + 1) := by
      calc 2 * A = (2 * A) ^ 1 := (pow_one _).symm
        _ ≤ (2 * A) ^ (J + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    calc A * (Kg + 1) ^ (J + 1) + A * Dc ^ (J + 1) ≤ 2 * A * ((Kg + 1) * Dc) ^ (J + 1) := by
          nlinarith
      _ ≤ (2 * A) ^ (J + 1) * ((Kg + 1) * Dc) ^ (J + 1) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = (2 * A * (Kg + 1) * Dc) ^ (J + 1) := by rw [← mul_pow]; ring
  have hwr : 0 ≤ (J.factorial : ℝ) * ‖w‖ ^ (-(J : ℝ)) := by positivity
  calc ‖formalStateSlope S X (L.graph upper q R x) - ∑ j ∈ Finset.range J, formalSlope S j X * h ^ j‖
      ≤ ‖formalStateSlope S X (L.graph upper q R x) - formalStateSlope S X (formalGraphTrunc S J X h)‖ +
        ‖formalStateSlope S X (formalGraphTrunc S J X h) -
          ∑ j ∈ Finset.range J, formalSlope S j X * h ^ j‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ Ls * ‖L.graph upper q R x - formalGraphTrunc S J X h‖ + Ms * (J * ‖h‖ / cs) ^ J :=
        add_le_add hlip hsr
    _ ≤ A * (Kg + 1) ^ (J + 1) * (J.factorial : ℝ) * ‖w‖ ^ (-(J : ℝ)) +
        A * Dc ^ (J + 1) * (J.factorial : ℝ) * ‖w‖ ^ (-(J : ℝ)) := add_le_add hT1 hT2
    _ = (A * (Kg + 1) ^ (J + 1) + A * Dc ^ (J + 1)) * ((J.factorial : ℝ) * ‖w‖ ^ (-(J : ℝ))) := by
        ring
    _ ≤ K ^ (J + 1) * ((J.factorial : ℝ) * ‖w‖ ^ (-(J : ℝ))) := mul_le_mul_of_nonneg_right hKJ hwr
    _ = K ^ (J + 1) * (J.factorial : ℝ) * ‖w‖ ^ (-(J : ℝ)) := by ring

end Hilbert16.AdditiveA
