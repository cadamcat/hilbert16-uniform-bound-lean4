import Hilbert16.AdditiveA.FormalGraph
import Hilbert16.AdditiveA.FormalGraphGevrey
import Hilbert16.AdditiveA.FormalLateral
import Hilbert16.AdditiveA.FormalTransform
import Hilbert16.AdditiveA.Pending.FormalGraphAnalytic
import Hilbert16.AdditiveA.Pending.FormalPartialDeriv
import Hilbert16.AdditiveA.Pending.GevreyAbsorb
import Hilbert16.AdditiveA.Pending.LateralFormalRoom
import Hilbert16.AdditiveA.Pending.NeighborField
import Hilbert16.AdditiveA.Pending.ResidualBound
import Hilbert16.AdditiveA.Pending.SegmentGronwall
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAArguments
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAEquation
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
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowPartial
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.LateralFormalArguments
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Optimal truncation error of the actual lateral graph

On a padded lateral point `w`, the actual graph is compared with the formal
truncation of order `J ≤ c |w|` along the horizontal segment of length
`(p/2) |w|` ending at `w` and coming from the side of the graph's zero-data
vertex. The difference solves the lateral equation linearized with a small
Lipschitz term and forced by the formal residual at `h = 1 / ζ`; its linear
part decays at rate at least `1/2` towards `w`. The residual vanishes to order
`J` and is at most `M (J |h| / c) ^ J` at the dummy radius `c / J`; the
starting value is merely bounded, and its exponentially decaying contribution
is below the optimal truncation size.
Source: `06-additive.tex:562–664`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem formalRoom_mono₂ (S : AdditiveASpec) {ρ ρ' η η' : ℝ} (hρ : ρ ≤ ρ') (hη : η ≤ η') :
    formalRoom S ρ η ⊆ formalRoom S ρ' η' :=
  fun _ hY => ⟨lt_of_lt_of_le hY.1 hρ, lt_of_lt_of_le hY.2 hη⟩

/-- The field arguments of a lateral point are the field arguments of its
formal arguments. -/
theorem additiveAArguments_eq_formalFieldArgs (G : AdditiveLateralGeometry) (S : AdditiveASpec)
    (upper : Bool) (q R : ℝ) (x : AdditiveLateralPoint S) (v : ℂ) :
    additiveAArguments G S upper q R x v =
      formalFieldArgs S (lateralFormalArguments G S upper q R x) v := by
  unfold additiveAArguments formalFieldArgs lateralFormalArguments
  simp only [Fin.append_left, Fin.append_right]

theorem additiveAFieldValue_eq_formalField (G : AdditiveLateralGeometry) (S : AdditiveASpec)
    (upper : Bool) (q R : ℝ) (x : AdditiveLateralPoint S) (v : ℂ) :
    additiveAFieldValue G S upper q R x v =
      formalField S (lateralFormalArguments G S upper q R x) v := by
  unfold additiveAFieldValue formalField
  rw [additiveAArguments_eq_formalFieldArgs]

theorem formalDiagonal_lateral (G : AdditiveLateralGeometry) (S : AdditiveASpec)
    (upper : Bool) (q R : ℝ) (x : AdditiveLateralPoint S) :
    formalDiagonal S (lateralFormalArguments G S upper q R x) =
      (S.sign : ℂ) * (1 + lateralSlowProfiles G S.slow upper q R x (Fin.last S.slow.count)) := by
  unfold formalDiagonal lateralFormalArguments
  simp only [Fin.append_left]

set_option maxHeartbeats 8000000 in
/-- Optimal truncation error of the actual graph at padded lateral points:
for `1 ≤ J ≤ c |w|` the graph differs from the formal truncation of order `J`
by at most `K ^ (J+1) J! |w| ^ (-J)`. Source: `06-additive.tex:562–664`. -/
theorem lateral_graph_remainder {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    {ε p : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ (upper : Bool) (q R : ℝ) (x : AdditiveLateralPoint S) (J : ℕ),
      L.geometry.threshold < q → 4 * q < R → x ∈ lateralCore L ε p upper q R → 1 ≤ J →
      (J : ℝ) ≤ c * ‖x.2.1‖ →
      ‖L.graph upper q R x - additiveASlowPartial L (formalCoeffs S) .graph J upper q R x‖ ≤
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
  obtain ⟨hUopen, hgan⟩ := formal_graph_analytic S hρ₀ hρS hρ1 hη₀ le_rfl
  obtain ⟨M, ch, hM, hch, hres⟩ := formal_graph_residual_bound S hρ₀ hρS hρ1 hη₀ le_rfl
  obtain ⟨ca, Ka, hca, hKa, habs⟩ := exp_le_gevrey_of_le (b := p / 4) (by positivity)
  set B := S.field.bound with hBdef
  have hB : 0 < B := S.field.bound_positive
  have hSr : 0 < S.stateRadius := S.stateRadius_positive
  set Lip := 2 * B / S.stateRadius with hLipdef
  have hLip : 0 ≤ Lip := by positivity
  set A := S.stateRadius + 2 * M + 1 with hAdef
  set Dc := 2 * Real.exp 1 / ch + 1 with hDcdef
  have hA1 : 1 ≤ A := by rw [hAdef]; linarith
  have hDc1 : 1 ≤ Dc := by
    rw [hDcdef]
    have : 0 ≤ 2 * Real.exp 1 / ch := by positivity
    linarith
  set K := 2 * A * Ka * Dc with hKdef
  set c := min (min ca (ch / 2)) (S.stateRadius / (16 * B)) with hcdef
  have hc : 0 < c := lt_min (lt_min hca (by positivity)) (by positivity)
  refine ⟨K, c, by positivity, hc, ?_⟩
  intro upper q R x J hq hR hx hJ hJc
  obtain ⟨hz, hwU, hball, ha⟩ := hx
  set z := x.1 with hzdef
  set w := x.2.1 with hwdef
  set a := x.2.2 with hadef
  set σ : ℝ := S.sign with hσdef
  have hσ : σ = -1 ∨ σ = 1 := S.sign_choice
  have hσ2 : (σ : ℂ) * σ = 1 := by rcases hσ with h | h <;> simp [h]
  have hσn : ‖(σ : ℂ)‖ = 1 := by rcases hσ with h | h <;> simp [h]
  set U := additivePolygon G.factor G.slope G.obstacle G.tilt q R upper with hUdef
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hc1 : c ≤ ca := (min_le_left _ _).trans (min_le_left _ _)
  have hc2 : c ≤ ch / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hc3 : c ≤ S.stateRadius / (16 * B) := min_le_right _ _
  have hwpos : 0 < ‖w‖ := by
    by_contra h
    push_neg at h
    have : c * ‖w‖ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le h
    linarith
  -- size of the lateral variable
  have hwbig : 16 * B / S.stateRadius ≤ ‖w‖ := by
    have h1 : 1 ≤ c * ‖w‖ := hJ1.trans hJc
    have h2 : c * ‖w‖ ≤ S.stateRadius / (16 * B) * ‖w‖ := mul_le_mul_of_nonneg_right hc3 hwpos.le
    have h3 : 1 ≤ S.stateRadius / (16 * B) * ‖w‖ := h1.trans h2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h3
    rw [div_le_iff₀ hSr]; linarith
  have hJch : (J : ℝ) * 2 ≤ ch * ‖w‖ := by
    have := hJc.trans (mul_le_mul_of_nonneg_right hc2 hwpos.le); linarith
  -- the segment
  set Ls := p / 2 * ‖w‖ with hLsdef
  have hLs : 0 < Ls := by positivity
  have hLsw : Ls ≤ ‖w‖ / 4 := by rw [hLsdef]; nlinarith
  set ζ : ℝ → ℂ := fun t => w + (σ : ℂ) * ((Ls - t : ℝ) : ℂ) with hζdef
  have hζdist : ∀ t ∈ Icc (0 : ℝ) Ls, ‖ζ t - w‖ ≤ Ls := by
    intro t ht
    simp only [hζdef, add_sub_cancel_left, norm_mul, hσn, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    rw [abs_of_nonneg (by linarith [ht.2])]; linarith [ht.1]
  have hζU : ∀ t ∈ Icc (0 : ℝ) Ls, ζ t ∈ U := by
    intro t ht
    refine hball ?_
    rw [mem_ball, dist_eq_norm]
    calc ‖ζ t - w‖ ≤ Ls := hζdist t ht
      _ < p * ‖w‖ := by rw [hLsdef]; nlinarith
  have hζnorm : ∀ t ∈ Icc (0 : ℝ) Ls, ‖w‖ / 2 ≤ ‖ζ t‖ := by
    intro t ht
    have h := norm_sub_norm_le w (w - ζ t)
    rw [sub_sub_cancel] at h
    have h2 : ‖w - ζ t‖ ≤ Ls := by rw [norm_sub_rev]; exact hζdist t ht
    linarith
  have hζ0 : ∀ t ∈ Icc (0 : ℝ) Ls, ζ t ≠ 0 := fun t ht h => by
    have := hζnorm t ht; rw [h, norm_zero] at this; linarith
  have hζL : ζ Ls = w := by simp [hζdef]
  have hζdom : ∀ t ∈ Icc (0 : ℝ) Ls, ζ t ∈ G.domain upper q R := fun t ht =>
    Set.mem_union_left _ (Set.mem_union_left _ (hζU t ht))
  -- points of the segment
  set P : ℝ → AdditiveLateralPoint S := fun t => (z, ζ t, a) with hPdef
  have hroom : ∀ t ∈ Icc (0 : ℝ) Ls,
      P t ∈ additiveAParameterDomain G S L.profileRadius L.parameterRadius upper q R ∧
      lateralFormalArguments G S upper q R (P t) ∈ formalRoom S (ρ₀ / 2) η₀ := by
    intro t ht
    obtain ⟨h1, h2⟩ := lateral_formal_room L hε0 (by linarith) hq hR (x := P t) hz (hζdom t ht) ha
    refine ⟨h1, formalRoom_mono₂ S ?_ ?_ h2⟩
    · have : min S.profileRadius (1 / 4) ≤ ρ₀ := min_le_min le_rfl (by norm_num)
      have hm0 : 0 ≤ min S.profileRadius (1 / 4) := le_min hSρ.le (by norm_num)
      nlinarith
    · have := L.parameterRadius_small
      have := L.parameterRadius_positive
      rw [hη₀def]; nlinarith
  -- the formal truncation along the segment
  set Pt : ℂ → ℂ := fun ξ => additiveASlowPartial L (formalCoeffs S) .graph J upper q R (z, ξ, a)
    with hPtdef
  set hh : ℂ → ℂ := fun ξ => Complex.exp (-G.logarithm upper q R ξ) with hhdef
  have hhinv : ∀ t ∈ Icc (0 : ℝ) Ls, hh (ζ t) = (ζ t)⁻¹ := by
    intro t ht
    simp only [hhdef, Complex.exp_neg, G.exponential upper q R (ζ t) hq hR (hζdom t ht)]
  have hhnorm : ∀ t ∈ Icc (0 : ℝ) Ls, ‖hh (ζ t)‖ ≤ 2 / ‖w‖ := by
    intro t ht
    rw [hhinv t ht, norm_inv]
    have := hζnorm t ht
    rw [inv_le_comm₀ (norm_pos_iff.mpr (hζ0 t ht)) (by positivity)]
    calc (2 / ‖w‖)⁻¹ = ‖w‖ / 2 := by rw [inv_div]
      _ ≤ ‖ζ t‖ := this
  have hhch : ∀ t ∈ Icc (0 : ℝ) Ls, ‖hh (ζ t)‖ ≤ ch / J := by
    intro t ht
    refine (hhnorm t ht).trans ?_
    rw [div_le_div_iff₀ hwpos (by positivity)]; linarith
  have hPtform : ∀ ξ, Pt ξ = formalGraphTrunc S J (lateralFormalArguments G S upper q R (z, ξ, a))
      (hh ξ) := by
    intro ξ
    simp only [hPtdef, additiveASlowPartial, formalGraphTrunc, hhdef, formalCoeffs]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  -- derivatives
  set X : ℝ → FormalPoint S := fun t => lateralFormalArguments G S upper q R (P t) with hXdef
  set Res : ℝ → ℂ := fun t => formalGraphResidual S J (X t) (hh (ζ t)) with hResdef
  have hgraphd : ∀ t ∈ Icc (0 : ℝ) Ls, HasDerivAt (fun ξ => L.graph upper q R (z, ξ, a))
      (additiveAEquation G S upper q R (P t) (L.graph upper q R (P t))) (ζ t) := fun t ht =>
    L.graph_equation upper q R (P t) hq hR (hroom t ht).1
  have hPtd : ∀ t ∈ Icc (0 : ℝ) Ls, HasDerivAt Pt
      (∑ j ∈ Finset.range J, hh (ζ t) ^ (j + 1) *
        (formalEuler S (formalGraph S j) (X t) - (j : ℂ) * formalGraph S j (X t))) (ζ t) := by
    intro t ht
    have h := formal_partial_hasDerivAt G S hq hR (f := formalGraph S) hUopen hgan
      (z := z) (a := a) (hζdom t ht)
      (formalRoom_mono S (by linarith) (hroom t ht).2) J
    simpa only [hPtdef, additiveASlowPartial, formalCoeffs] using h
  -- the identity for the derivative of the difference
  have hEd : ∀ t ∈ Icc (0 : ℝ) Ls,
      additiveAEquation G S upper q R (P t) (L.graph upper q R (P t)) -
        (∑ j ∈ Finset.range J, hh (ζ t) ^ (j + 1) *
          (formalEuler S (formalGraph S j) (X t) - (j : ℂ) * formalGraph S j (X t))) =
      (S.sign : ℂ) * (1 + lateralSlowProfiles G S.slow upper q R (P t) (Fin.last S.slow.count)) *
          (L.graph upper q R (P t) - Pt (ζ t)) +
        hh (ζ t) * (additiveAFieldValue G S upper q R (P t) (L.graph upper q R (P t)) -
          additiveAFieldValue G S upper q R (P t) (Pt (ζ t))) - Res t := by
    intro t ht
    have hPP : Pt (ζ t) = formalGraphTrunc S J (X t) (hh (ζ t)) := hPtform (ζ t)
    simp only [hResdef, formalGraphResidual, additiveAEquation]
    rw [hPP, ← formalDiagonal_lateral G S upper q R (P t),
      additiveAFieldValue_eq_formalField, additiveAFieldValue_eq_formalField, ← hPP]
    have hx1 : (P t).2.1 = ζ t := rfl
    rw [hx1, hhinv t ht]
    simp only [hXdef]
    ring
  -- the real parametrization
  set f : ℝ → ℂ := fun t => L.graph upper q R (P t) - Pt (ζ t) with hfdef
  set F : ℝ → ℂ := fun t => -(σ : ℂ) *
    (additiveAEquation G S upper q R (P t) (L.graph upper q R (P t)) -
      (∑ j ∈ Finset.range J, hh (ζ t) ^ (j + 1) *
        (formalEuler S (formalGraph S j) (X t) - (j : ℂ) * formalGraph S j (X t)))) with hFdef
  set m : ℝ → ℂ := fun t =>
    -(1 + lateralSlowProfiles G S.slow upper q R (P t) (Fin.last S.slow.count)) with hmdef
  have hζd : ∀ t : ℝ, HasDerivAt ζ (-(σ : ℂ)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => ((Ls - s : ℝ) : ℂ)) (-1 : ℂ) t := by
      have := ((hasDerivAt_id t).const_sub Ls).ofReal_comp
      simpa using this
    have h2 := (h1.const_mul (σ : ℂ)).const_add w
    simpa [hζdef] using h2
  have hfd : ∀ t ∈ Icc (0 : ℝ) Ls, HasDerivAt f (F t) t := by
    intro t ht
    have h1 := (hgraphd t ht).comp t (hζd t)
    have h2 := (hPtd t ht).comp t (hζd t)
    have h3 := h1.sub h2
    have e : F t = (additiveAEquation G S upper q R (P t) (L.graph upper q R (P t))) * -(σ : ℂ) -
        (∑ j ∈ Finset.range J, hh (ζ t) ^ (j + 1) *
          (formalEuler S (formalGraph S j) (X t) - (j : ℂ) * formalGraph S j (X t))) * -(σ : ℂ) := by
      simp only [hFdef]; ring
    rw [e]
    exact h3
  -- bounds along the segment
  have hfield : ∀ t ∈ Icc (0 : ℝ) Ls,
      ‖lateralSlowProfiles G S.slow upper q R (P t) (Fin.last S.slow.count)‖ ≤ 1 / 4 ∧
      ‖additiveAFieldValue G S upper q R (P t) (L.graph upper q R (P t)) -
          additiveAFieldValue G S upper q R (P t) (Pt (ζ t))‖ ≤ Lip * ‖f t‖ ∧
      ‖Pt (ζ t)‖ ≤ S.stateRadius / 16 ∧ ‖Res t‖ ≤ M * (J * ‖hh (ζ t)‖ / ch) ^ J := by
    intro t ht
    obtain ⟨hZ, hLipf, -⟩ := neighbor_field_estimates L hq hR (hroom t ht).1
    obtain ⟨hPs, hRs⟩ := hres J hJ (X t) (hroom t ht).2 (hh (ζ t)) (hhch t ht)
    have hPs' : ‖Pt (ζ t)‖ ≤ S.stateRadius / 16 := by rw [hPtform]; exact hPs
    have hgs : ‖L.graph upper q R (P t)‖ ≤ S.stateRadius / 2 := by
      have h1 := L.graph_small upper q R (P t) hq hR (hroom t ht).1
      have h2 := L.stateRadius_small
      linarith
    refine ⟨hZ, ?_, hPs', hRs⟩
    exact hLipf _ _ hgs (by linarith)
  set β := M * (2 * J / (ch * ‖w‖)) ^ J with hβdef
  have hβ0 : 0 ≤ β := by positivity
  have hle : ∀ t ∈ Icc (0 : ℝ) Ls, ‖F t - m t * f t‖ ≤ 1 / 4 * ‖f t‖ + β := by
    intro t ht
    obtain ⟨hZ, hLf, -, hRs⟩ := hfield t ht
    have e : F t - m t * f t = -(σ : ℂ) * (hh (ζ t) *
        (additiveAFieldValue G S upper q R (P t) (L.graph upper q R (P t)) -
          additiveAFieldValue G S upper q R (P t) (Pt (ζ t)))) + (σ : ℂ) * Res t := by
      have hEdt := hEd t ht
      simp only [hFdef, hmdef, hfdef]
      rw [hEdt]
      have : (σ : ℂ) = (S.sign : ℂ) := rfl
      rw [← this]
      linear_combination (-(1 + lateralSlowProfiles G S.slow upper q R (P t)
        (Fin.last S.slow.count)) * (L.graph upper q R (P t) - Pt (ζ t))) * hσ2
    rw [e]
    have hRs' : ‖Res t‖ ≤ β := by
      refine hRs.trans ?_
      rw [hβdef]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ J) hM.le
      rw [div_le_div_iff₀ hch (by positivity)]
      have := hhnorm t ht
      have h2 : (J : ℝ) * ‖hh (ζ t)‖ * ‖w‖ ≤ J * 2 := by
        have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ J)
        rw [mul_div_assoc'] at this
        rw [le_div_iff₀ hwpos] at this
        linarith
      nlinarith
    have hhd : ‖hh (ζ t)‖ * Lip ≤ 1 / 4 := by
      have h1 := hhnorm t ht
      calc ‖hh (ζ t)‖ * Lip ≤ 2 / ‖w‖ * Lip := mul_le_mul_of_nonneg_right h1 hLip
        _ ≤ 1 / 4 := by
          rw [hLipdef, div_mul_div_comm, div_le_iff₀ (by positivity)]
          rw [div_le_iff₀ hSr] at hwbig
          nlinarith
    calc ‖-(σ : ℂ) * (hh (ζ t) * (additiveAFieldValue G S upper q R (P t)
            (L.graph upper q R (P t)) - additiveAFieldValue G S upper q R (P t) (Pt (ζ t)))) +
          (σ : ℂ) * Res t‖
        ≤ ‖hh (ζ t)‖ * (Lip * ‖f t‖) + ‖Res t‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_neg, hσn, one_mul, norm_mul, hσn, one_mul]
          gcongr
      _ ≤ 1 / 4 * ‖f t‖ + β := by
          have : ‖hh (ζ t)‖ * (Lip * ‖f t‖) ≤ 1 / 4 * ‖f t‖ := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hhd (norm_nonneg _)
          linarith
  have hre : ∀ t ∈ Icc (0 : ℝ) Ls, (m t).re + 1 / 4 ≤ -(1 / 2) := by
    intro t ht
    obtain ⟨hZ, -⟩ := hfield t ht
    have h1 := Complex.re_le_norm (lateralSlowProfiles G S.slow upper q R (P t)
      (Fin.last S.slow.count))
    have h2 : -‖lateralSlowProfiles G S.slow upper q R (P t) (Fin.last S.slow.count)‖ ≤
        (lateralSlowProfiles G S.slow upper q R (P t) (Fin.last S.slow.count)).re := by
      have := Complex.abs_re_le_norm (lateralSlowProfiles G S.slow upper q R (P t)
        (Fin.last S.slow.count))
      linarith [neg_abs_le (lateralSlowProfiles G S.slow upper q R (P t)
        (Fin.last S.slow.count)).re]
    simp only [hmdef, Complex.neg_re, Complex.add_re, Complex.one_re]
    linarith
  have hgron := norm_le_of_deriv_sub_mul_le_add hLs.le (by norm_num) hβ0 (by norm_num : (0 : ℝ) < 1 / 2)
    hfd hre hle
  -- the starting value
  have hf0 : ‖f 0‖ ≤ S.stateRadius := by
    have ht0 : (0 : ℝ) ∈ Icc (0 : ℝ) Ls := ⟨le_rfl, hLs.le⟩
    obtain ⟨-, -, hPs, -⟩ := hfield 0 ht0
    have h1 := L.graph_small upper q R (P 0) hq hR (hroom 0 ht0).1
    have h2 := L.stateRadius_small
    have := norm_sub_le (L.graph upper q R (P 0)) (Pt (ζ 0))
    simp only [hfdef]
    linarith
  have hfL : f Ls = L.graph upper q R x - additiveASlowPartial L (formalCoeffs S) .graph J
      upper q R x := by
    show L.graph upper q R (z, ζ Ls, a) - Pt (ζ Ls) = _
    rw [hζL]
  rw [← hfL]
  -- the two contributions
  have hwJ : ‖w‖ ^ (-(J : ℝ)) = (‖w‖ ^ J)⁻¹ := by
    rw [Real.rpow_neg hwpos.le, Real.rpow_natCast]
  have hfacJ : (J : ℝ) ^ J ≤ Real.exp 1 ^ J * (J.factorial : ℝ) := by
    have h := Real.pow_div_factorial_le_exp (x := (J : ℝ)) (Nat.cast_nonneg J) J
    rw [div_le_iff₀ (by positivity)] at h
    calc (J : ℝ) ^ J ≤ Real.exp J * (J.factorial : ℝ) := h
      _ = Real.exp 1 ^ J * (J.factorial : ℝ) := by rw [← Real.exp_nat_mul]; ring_nf
  have hT1 : ‖f 0‖ * Real.exp (-(1 / 2 * (Ls - 0))) ≤
      A * Ka ^ (J + 1) * (J.factorial : ℝ) * ‖w‖ ^ (-(J : ℝ)) := by
    have h1 := habs ‖w‖ J hwpos hJ (hJc.trans (mul_le_mul_of_nonneg_right hc1 hwpos.le))
    have e : -(1 / 2 * (Ls - 0)) = -(p / 4 * ‖w‖) := by rw [hLsdef]; ring
    rw [e]
    have hA : S.stateRadius ≤ A := by rw [hAdef]; linarith
    calc ‖f 0‖ * Real.exp (-(p / 4 * ‖w‖)) ≤ A * (Ka ^ (J + 1) * (J.factorial : ℝ) *
          ‖w‖ ^ (-(J : ℝ))) :=
        mul_le_mul (hf0.trans hA) h1 (Real.exp_pos _).le (by linarith)
      _ = A * Ka ^ (J + 1) * (J.factorial : ℝ) * ‖w‖ ^ (-(J : ℝ)) := by ring
  have hT2 : β / (1 / 2) ≤ A * Dc ^ (J + 1) * (J.factorial : ℝ) * ‖w‖ ^ (-(J : ℝ)) := by
    rw [hβdef, hwJ]
    have e : (2 * (J : ℝ) / (ch * ‖w‖)) ^ J = (2 / ch) ^ J * (J : ℝ) ^ J * (‖w‖ ^ J)⁻¹ := by
      rw [div_pow, mul_pow, mul_pow, div_pow]; field_simp
    rw [e]
    have hD : 2 * Real.exp 1 / ch ≤ Dc := by rw [hDcdef]; linarith
    have hDJ : (2 / ch) ^ J * Real.exp 1 ^ J ≤ Dc ^ (J + 1) := by
      rw [← mul_pow]
      calc (2 / ch * Real.exp 1) ^ J ≤ Dc ^ J := by
            refine pow_le_pow_left₀ (by positivity) ?_ J
            calc 2 / ch * Real.exp 1 = 2 * Real.exp 1 / ch := by ring
              _ ≤ Dc := hD
        _ ≤ Dc ^ (J + 1) := pow_le_pow_right₀ hDc1 (by omega)
    have hM2 : 2 * M ≤ A := by rw [hAdef]; linarith
    have hwJ0 : 0 ≤ (‖w‖ ^ J)⁻¹ := by positivity
    calc M * ((2 / ch) ^ J * (J : ℝ) ^ J * (‖w‖ ^ J)⁻¹) / (1 / 2)
        = 2 * M * ((2 / ch) ^ J * (J : ℝ) ^ J) * (‖w‖ ^ J)⁻¹ := by ring
      _ ≤ A * ((2 / ch) ^ J * (Real.exp 1 ^ J * (J.factorial : ℝ))) * (‖w‖ ^ J)⁻¹ := by
          gcongr
      _ = A * ((2 / ch) ^ J * Real.exp 1 ^ J) * (J.factorial : ℝ) * (‖w‖ ^ J)⁻¹ := by ring
      _ ≤ A * Dc ^ (J + 1) * (J.factorial : ℝ) * (‖w‖ ^ J)⁻¹ := by gcongr
  have hKJ : A * Ka ^ (J + 1) + A * Dc ^ (J + 1) ≤ K ^ (J + 1) := by
    rw [hKdef]
    have h1 : Ka ^ (J + 1) ≤ (Ka * Dc) ^ (J + 1) := by
      rw [mul_pow]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hDc1)
    have h2 : Dc ^ (J + 1) ≤ (Ka * Dc) ^ (J + 1) := by
      rw [mul_pow]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hKa)
    have h3 : 2 * A ≤ (2 * A) ^ (J + 1) := by
      calc 2 * A = (2 * A) ^ 1 := (pow_one _).symm
        _ ≤ (2 * A) ^ (J + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    calc A * Ka ^ (J + 1) + A * Dc ^ (J + 1) ≤ 2 * A * (Ka * Dc) ^ (J + 1) := by nlinarith
      _ ≤ (2 * A) ^ (J + 1) * (Ka * Dc) ^ (J + 1) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = (2 * A * Ka * Dc) ^ (J + 1) := by rw [← mul_pow]; ring
  have hwr : 0 ≤ (J.factorial : ℝ) * ‖w‖ ^ (-(J : ℝ)) := by positivity
  calc ‖f Ls‖ ≤ ‖f 0‖ * Real.exp (-(1 / 2 * (Ls - 0))) + β / (1 / 2) := hgron
    _ ≤ A * Ka ^ (J + 1) * (J.factorial : ℝ) * ‖w‖ ^ (-(J : ℝ)) +
        A * Dc ^ (J + 1) * (J.factorial : ℝ) * ‖w‖ ^ (-(J : ℝ)) := add_le_add hT1 hT2
    _ = (A * Ka ^ (J + 1) + A * Dc ^ (J + 1)) * ((J.factorial : ℝ) * ‖w‖ ^ (-(J : ℝ))) := by ring
    _ ≤ K ^ (J + 1) * ((J.factorial : ℝ) * ‖w‖ ^ (-(J : ℝ))) :=
        mul_le_mul_of_nonneg_right hKJ hwr
    _ = K ^ (J + 1) * (J.factorial : ℝ) * ‖w‖ ^ (-(J : ℝ)) := by ring

end Hilbert16.AdditiveA
