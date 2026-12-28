import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditiveB.ChargeDescriptionDeriv
import Hilbert16.AdditiveB.Pending.ChargeDescriptionWordsRatio.CapPiece
import Hilbert16.Blueprint.Controls
/-! # The derivative of a capped kernel piece in the bounded arguments

Cauchy along a direction of the bounded arguments on discs of fixed radius: the discs do not move
the inner clock or the ratio argument, so the cap passes through.
Source: `06-additive.tex:1197–1208`. -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint
open Hilbert16.AdditiveA (additiveAClockRoom additiveInnerRoom)

namespace WordJets

open Hilbert16.AdditiveA
open scoped BigOperators

lemma capDerivW_inner_formal {a d : ℕ} {radius : ℝ} {inner : Set ℂ}
    {room room' : Set (ComplexSpace a)} {spread cap δ_w : ℝ}
    (hr : 0 < radius) (hδ_w : 0 < δ_w)
    (hroom : ∀ w ∈ room', Metric.ball w δ_w ⊆ room)
    (v_w : ComplexSpace a) (P : CapPiece a d radius inner room spread cap) :
    CapPiece.InnerFormalProp d radius inner room' spread cap
      (fun j R q ζ w =>
        fderiv ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => P.fringe j R p.1 p.2.1 p.2.2)
          (q, ζ, w) (0, 0, v_w))
      (fun jQ jq κ w => fderiv ℂ (P.formal jQ jq κ) w v_w) := by
  let η : ℝ := δ_w / (8 * (‖v_w‖ + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hw_mem : ∀ w ∈ room', ∀ t ∈ Metric.ball (0 : ℂ) (4 * η), w + t • v_w ∈ room :=
    fun _ hw _ ht => derivW_mem hδ_w hroom v_w hw ht
  have hsub_2_4 : Metric.ball (0 : ℂ) (2 * η) ⊆ Metric.ball 0 (4 * η) :=
    Metric.ball_subset_ball (by linarith)
  obtain ⟨G_f, hG_f, hfb⟩ := P.formal_bound
  obtain ⟨G, p₀, hG, hp₀, hif⟩ := P.inner_formal
  refine ⟨G, p₀, hG, hp₀, fun p hp hp_le => ?_⟩
  obtain ⟨d, C, hd, hC, hb⟩ := hif p hp hp_le
  refine ⟨d, C / η, hd, div_pos hC hη, fun jQ R q ζ w hq hqR hζ hw hcap J hJ1 hJ2 => ?_⟩
  have hser : ∀ jq : ℕ, AnalyticOnNhd ℂ
      (fun t : ℂ => chargeSeries (fun κ => P.formal jQ jq κ (w + t • v_w)) ζ)
      (Metric.ball 0 (4 * η)) ∧
      deriv (fun t : ℂ => chargeSeries (fun κ => P.formal jQ jq κ (w + t • v_w)) ζ) 0 =
        chargeSeries (fun κ => fderiv ℂ (P.formal jQ jq κ) w v_w) ζ := fun jq =>
    chargeSeries_slice_w hη
      (by positivity : 0 ≤ G_f ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ))
      (by positivity : 0 < 2 * radius)
      (by linarith : radius < 2 * radius) hζ
      (hw_mem w hw) (fun κ => P.formal_analytic jQ jq κ) (fun κ w' hw' => hfb jQ jq κ w' hw')
  let G_fr : ℂ × (Fin 5 → ℂ) × ComplexSpace a → ℂ :=
    fun pt => P.fringe jQ R pt.1 pt.2.1 pt.2.2
  let g : ℂ → ℂ := fun t => P.fringe jQ R q ζ (w + t • v_w) -
    ∑ jq ∈ Finset.range J,
      chargeSeries (fun κ => P.formal jQ jq κ (w + t • v_w)) ζ * q⁻¹ ^ jq
  have hfr_hd : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
      HasDerivAt (fun u : ℂ => P.fringe jQ R q ζ (w + u • v_w))
        (fderiv ℂ G_fr (q, ζ, w + t • v_w) (0, 0, v_w)) t := by
    intro t ht
    have hd_fr : DifferentiableAt ℂ G_fr (q, ζ, w + t • v_w) :=
      (P.fringe_analytic jQ R (q, ζ, w + t • v_w)
        ⟨hq, hqR, hζ, hw_mem w hw t (hsub_2_4 ht), hcap⟩).differentiableAt
    have hlin : HasDerivAt (fun u : ℂ => (q, ζ, w + u • v_w)) (0, 0, v_w) t :=
      hasDerivAt_prodMk (hasDerivAt_const t q)
        (hasDerivAt_prodMk (hasDerivAt_const t ζ)
          (by simpa using ((hasDerivAt_id t).smul_const v_w).const_add w))
    exact HasFDerivAt.comp_hasDerivAt_of_eq t hd_fr.hasFDerivAt hlin rfl
  have hsum_an : ∀ t ∈ Metric.ball (0 : ℂ) (4 * η),
      AnalyticAt ℂ (fun u : ℂ => ∑ jq ∈ Finset.range J,
        chargeSeries (fun κ => P.formal jQ jq κ (w + u • v_w)) ζ * q⁻¹ ^ jq) t := fun t ht =>
    Finset.analyticAt_fun_sum _ fun jq _ => ((hser jq).1 t ht).mul analyticAt_const
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (2 * η)) := fun t ht =>
    ((hfr_hd t ht).differentiableAt.sub
      (hsum_an t (hsub_2_4 ht)).differentiableAt).differentiableWithinAt
  have h0_2 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * η) := Metric.mem_ball_self (by positivity)
  have h0_4 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (4 * η) := Metric.mem_ball_self (by positivity)
  have hderiv0 : deriv g 0 =
      fderiv ℂ G_fr (q, ζ, w) (0, 0, v_w) -
        ∑ jq ∈ Finset.range J,
          chargeSeries (fun κ => fderiv ℂ (P.formal jQ jq κ) w v_w) ζ * q⁻¹ ^ jq := by
    have h1 : HasDerivAt (fun t : ℂ => P.fringe jQ R q ζ (w + t • v_w))
        (fderiv ℂ G_fr (q, ζ, w) (0, 0, v_w)) 0 := by
      simpa using hfr_hd 0 h0_2
    have h2 := hasDerivAt_finset_sum (Finset.range J)
      (fun jq t => chargeSeries (fun κ => P.formal jQ jq κ (w + t • v_w)) ζ * q⁻¹ ^ jq)
      (fun jq => chargeSeries (fun κ => fderiv ℂ (P.formal jQ jq κ) w v_w) ζ * q⁻¹ ^ jq) 0
      (fun jq _ => by
        have hd_s := ((hser jq).1 0 h0_4).differentiableAt.hasDerivAt
        rw [(hser jq).2] at hd_s
        exact hd_s.mul_const (q⁻¹ ^ jq))
    exact (h1.sub h2).deriv
  have hcauchy := norm_deriv_le_of_doubled_ball hη hg_diff
    (fun t ht => hb jQ R q ζ (w + t • v_w) hq hqR hζ (hw_mem w hw t (hsub_2_4 ht)) hcap J hJ1 hJ2)
    (Metric.mem_ball_self hη)
  rw [hderiv0] at hcauchy
  calc ‖_‖ ≤ (C * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖))) / η := hcauchy
    _ = (C / η) * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖)) := by ring

lemma capDerivW_infinite_anchor {a d : ℕ} {radius : ℝ} {inner : Set ℂ}
    {room room' : Set (ComplexSpace a)} {spread cap δ_w : ℝ}
    (hr : 0 < radius) (hδ_w : 0 < δ_w)
    (hroom : ∀ w ∈ room', Metric.ball w δ_w ⊆ room)
    (v_w : ComplexSpace a) (P : CapPiece a d radius inner room spread cap) :
    CapPiece.InfiniteAnchorProp d radius inner room' spread cap
      (fun j R q ζ w =>
        fderiv ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => P.fringe j R p.1 p.2.1 p.2.2)
          (q, ζ, w) (0, 0, v_w))
      (fun jQ α q ζ' w =>
        fderiv ℂ (fun p : ℂ × (Fin 3 → ℂ) × ComplexSpace a => P.infinite jQ α p.1 p.2.1 p.2.2)
          (q, ζ', w) (0, 0, v_w)) := by
  let η : ℝ := δ_w / (8 * (‖v_w‖ + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hw_mem : ∀ w ∈ room', ∀ t ∈ Metric.ball (0 : ℂ) (4 * η), w + t • v_w ∈ room :=
    fun _ hw _ ht => derivW_mem hδ_w hroom v_w hw ht
  have hsub_2_4 : Metric.ball (0 : ℂ) (2 * η) ⊆ Metric.ball 0 (4 * η) :=
    Metric.ball_subset_ball (by linarith)
  obtain ⟨G, hG, ha⟩ := P.infinite_anchor
  refine ⟨G, hG, fun N => ?_⟩
  obtain ⟨C, hC, hb⟩ := ha N
  refine ⟨C / η, div_pos hC hη, fun jQ R q ζ w hq hqR hζ hw hcap => ?_⟩
  have hζ_r : ζ ∈ Metric.ball 0 radius :=
    Metric.ball_subset_ball (half_le_self hr.le) hζ
  have htail_r : chargeTail ζ ∈ Metric.ball 0 radius := by
    rw [Metric.mem_ball, dist_zero_right] at hζ_r ⊢
    refine (pi_norm_lt_iff hr).mpr fun m => ?_
    fin_cases m <;> exact (norm_le_pi_norm ζ _).trans_lt hζ_r
  let G_fr : ℂ × (Fin 5 → ℂ) × ComplexSpace a → ℂ :=
    fun p => P.fringe jQ R p.1 p.2.1 p.2.2
  let G_inf : (Fin 2 → ℕ) → ℂ × (Fin 3 → ℂ) × ComplexSpace a → ℂ :=
    fun α p => P.infinite jQ α p.1 p.2.1 p.2.2
  let g : ℂ → ℂ := fun t => P.fringe jQ R q ζ (w + t • v_w) -
    chargeProfileSum N (P.infinite jQ) q ζ (w + t • v_w)
  have hfr_hd : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
      HasDerivAt (fun u : ℂ => P.fringe jQ R q ζ (w + u • v_w))
        (fderiv ℂ G_fr (q, ζ, w + t • v_w) (0, 0, v_w)) t := by
    intro t ht
    have hd_fr : DifferentiableAt ℂ G_fr (q, ζ, w + t • v_w) :=
      (P.fringe_analytic jQ R (q, ζ, w + t • v_w)
        ⟨hq, hqR, hζ_r, hw_mem w hw t (hsub_2_4 ht), hcap⟩).differentiableAt
    have hlin : HasDerivAt (fun u : ℂ => (q, ζ, w + u • v_w)) (0, 0, v_w) t :=
      hasDerivAt_prodMk (hasDerivAt_const t q)
        (hasDerivAt_prodMk (hasDerivAt_const t ζ)
          (by simpa using ((hasDerivAt_id t).smul_const v_w).const_add w))
    exact HasFDerivAt.comp_hasDerivAt_of_eq t hd_fr.hasFDerivAt hlin rfl
  have hinf_hd : ∀ α : Fin 2 → ℕ, ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
      HasDerivAt (fun u : ℂ => P.infinite jQ α q (chargeTail ζ) (w + u • v_w))
        (fderiv ℂ (G_inf α) (q, chargeTail ζ, w + t • v_w) (0, 0, v_w)) t := by
    intro α t ht
    have hd_inf : DifferentiableAt ℂ (G_inf α) (q, chargeTail ζ, w + t • v_w) :=
      (P.infinite_analytic jQ α (q, chargeTail ζ, w + t • v_w)
        ⟨hq, htail_r, hw_mem w hw t (hsub_2_4 ht)⟩).differentiableAt
    have hlin : HasDerivAt (fun u : ℂ => (q, chargeTail ζ, w + u • v_w)) (0, 0, v_w) t :=
      hasDerivAt_prodMk (hasDerivAt_const t q)
        (hasDerivAt_prodMk (hasDerivAt_const t (chargeTail ζ))
          (by simpa using ((hasDerivAt_id t).smul_const v_w).const_add w))
    exact HasFDerivAt.comp_hasDerivAt_of_eq t hd_inf.hasFDerivAt hlin rfl
  have hprof_hd : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
      HasDerivAt (fun u : ℂ => chargeProfileSum N (P.infinite jQ) q ζ (w + u • v_w))
        (∑ a₀ ∈ Finset.range N, ∑ a₁ ∈ Finset.range (N - a₀),
          fderiv ℂ (G_inf ![a₀, a₁]) (q, chargeTail ζ, w + t • v_w) (0, 0, v_w) *
            ζ 0 ^ a₀ * ζ 1 ^ a₁) t := by
    intro t ht
    unfold chargeProfileSum
    refine hasDerivAt_finset_sum _ _ _ t fun a₀ _ => ?_
    refine hasDerivAt_finset_sum _ _ _ t fun a₁ _ => ?_
    exact ((hinf_hd ![a₀, a₁] t ht).mul_const (ζ 0 ^ a₀)).mul_const (ζ 1 ^ a₁)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (2 * η)) :=
    fun t ht => ((hfr_hd t ht).sub (hprof_hd t ht)).differentiableAt.differentiableWithinAt
  have h0_2 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * η) := Metric.mem_ball_self (by positivity)
  have hg_deriv0 : deriv g 0 =
      fderiv ℂ G_fr (q, ζ, w) (0, 0, v_w) -
        chargeProfileSum N (fun α q' ζ' w' =>
          fderiv ℂ (G_inf α) (q', ζ', w') (0, 0, v_w)) q ζ w := by
    have h1 : HasDerivAt (fun u : ℂ => P.fringe jQ R q ζ (w + u • v_w))
        (fderiv ℂ G_fr (q, ζ, w) (0, 0, v_w)) 0 := by
      simpa using hfr_hd 0 h0_2
    have h2 : HasDerivAt (fun u : ℂ => chargeProfileSum N (P.infinite jQ) q ζ (w + u • v_w))
        (chargeProfileSum N (fun α q' ζ' w' =>
          fderiv ℂ (G_inf α) (q', ζ', w') (0, 0, v_w)) q ζ w) 0 := by
      simpa [chargeProfileSum] using hprof_hd 0 h0_2
    exact (h1.sub h2).deriv
  have hcauchy := norm_deriv_le_of_doubled_ball hη hg_diff
    (fun t ht => hb jQ R q ζ (w + t • v_w) hq hqR hζ (hw_mem w hw t (hsub_2_4 ht)) hcap)
    (Metric.mem_ball_self hη)
  rw [hg_deriv0] at hcauchy
  calc ‖_‖ ≤ (C * G ^ (jQ + 1) * (jQ.factorial : ℝ) *
        (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N)) / η := hcauchy
    _ = (C / η) * G ^ (jQ + 1) * (jQ.factorial : ℝ) *
        (max ‖ζ 0‖ ‖ζ 1‖ ^ N + R⁻¹ ^ N) := by ring

lemma capDerivW_infinite_formal {a d : ℕ} {radius : ℝ} {inner : Set ℂ}
    {room room' : Set (ComplexSpace a)} {spread cap δ_w : ℝ}
    (hr : 0 < radius) (hδ_w : 0 < δ_w)
    (hroom : ∀ w ∈ room', Metric.ball w δ_w ⊆ room)
    (v_w : ComplexSpace a) (P : CapPiece a d radius inner room spread cap) (α : Fin 2 → ℕ) :
    KernelPiece.InfiniteFormalProp radius inner room'
      (fun jQ jq κ w => fderiv ℂ (P.formal jQ jq κ) w v_w)
      (fun jQ α q ζ' w =>
        fderiv ℂ (fun p : ℂ × (Fin 3 → ℂ) × ComplexSpace a => P.infinite jQ α p.1 p.2.1 p.2.2)
          (q, ζ', w) (0, 0, v_w)) α := by
  let η : ℝ := δ_w / (8 * (‖v_w‖ + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hw_mem : ∀ w ∈ room', ∀ t ∈ Metric.ball (0 : ℂ) (4 * η), w + t • v_w ∈ room :=
    fun _ hw _ ht => derivW_mem hδ_w hroom v_w hw ht
  have hsub_2_4 : Metric.ball (0 : ℂ) (2 * η) ⊆ Metric.ball 0 (4 * η) :=
    Metric.ball_subset_ball (by linarith)
  obtain ⟨G_f, hG_f, hfb⟩ := P.formal_bound
  obtain ⟨G, p₀, hG, hp₀, hif⟩ := P.infinite_formal α
  refine ⟨G, p₀, hG, hp₀, fun p hp hp_le => ?_⟩
  obtain ⟨d, C, hd, hC, hb⟩ := hif p hp hp_le
  refine ⟨d, C / η, hd, div_pos hC hη, fun jQ q ζ' w hq hζ' hw J hJ1 hJ2 => ?_⟩
  have hser : ∀ jq : ℕ, AnalyticOnNhd ℂ
      (fun t : ℂ => chargeSeries
        (fun κ' => P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] (w + t • v_w)) ζ')
      (Metric.ball 0 (4 * η)) ∧
      deriv (fun t : ℂ => chargeSeries
        (fun κ' => P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] (w + t • v_w)) ζ') 0 =
        chargeSeries
          (fun κ' => fderiv ℂ (P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2]) w v_w) ζ' := by
    intro jq
    let C_ser : ℝ := G_f ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
      (2 * radius) ^ (α 0 + α 1)
    refine chargeSeries_slice_w (C := C_ser) hη (by dsimp [C_ser]; positivity)
      (by positivity : 0 < 2 * radius) (by linarith : radius < 2 * radius) hζ'
      (hw_mem w hw) (fun κ' => P.formal_analytic jQ jq _) fun κ' w' hw' => ?_
    have h := hfb jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] w' hw'
    rw [sum_embedTail, pow_add (2 * radius), ← div_div] at h
    exact h
  let G_inf : ℂ × (Fin 3 → ℂ) × ComplexSpace a → ℂ :=
    fun p => P.infinite jQ α p.1 p.2.1 p.2.2
  let g : ℂ → ℂ := fun t => P.infinite jQ α q ζ' (w + t • v_w) -
    ∑ jq ∈ Finset.range J,
      chargeSeries (fun κ' =>
        P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] (w + t • v_w)) ζ' * q⁻¹ ^ jq
  have hinf_hd : ∀ t ∈ Metric.ball (0 : ℂ) (2 * η),
      HasDerivAt (fun u : ℂ => P.infinite jQ α q ζ' (w + u • v_w))
        (fderiv ℂ G_inf (q, ζ', w + t • v_w) (0, 0, v_w)) t := by
    intro t ht
    have hd_inf : DifferentiableAt ℂ G_inf (q, ζ', w + t • v_w) :=
      (P.infinite_analytic jQ α (q, ζ', w + t • v_w)
        ⟨hq, hζ', hw_mem w hw t (hsub_2_4 ht)⟩).differentiableAt
    have hlin : HasDerivAt (fun u : ℂ => (q, ζ', w + u • v_w)) (0, 0, v_w) t :=
      hasDerivAt_prodMk (hasDerivAt_const t q)
        (hasDerivAt_prodMk (hasDerivAt_const t ζ')
          (by simpa using ((hasDerivAt_id t).smul_const v_w).const_add w))
    exact HasFDerivAt.comp_hasDerivAt_of_eq t hd_inf.hasFDerivAt hlin rfl
  have hsum_an : ∀ t ∈ Metric.ball (0 : ℂ) (4 * η),
      AnalyticAt ℂ (fun u : ℂ => ∑ jq ∈ Finset.range J,
        chargeSeries (fun κ' =>
          P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] (w + u • v_w)) ζ' * q⁻¹ ^ jq) t :=
    fun t ht => Finset.analyticAt_fun_sum _ fun jq _ => ((hser jq).1 t ht).mul analyticAt_const
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (2 * η)) := fun t ht =>
    ((hinf_hd t ht).differentiableAt.sub
      (hsum_an t (hsub_2_4 ht)).differentiableAt).differentiableWithinAt
  have h0_2 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (2 * η) := Metric.mem_ball_self (by positivity)
  have h0_4 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (4 * η) := Metric.mem_ball_self (by positivity)
  have hderiv0 : deriv g 0 =
      fderiv ℂ G_inf (q, ζ', w) (0, 0, v_w) -
        ∑ jq ∈ Finset.range J,
          chargeSeries (fun κ' =>
            fderiv ℂ (P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2]) w v_w) ζ' * q⁻¹ ^ jq := by
    have h1 : HasDerivAt (fun t : ℂ => P.infinite jQ α q ζ' (w + t • v_w))
        (fderiv ℂ G_inf (q, ζ', w) (0, 0, v_w)) 0 := by
      simpa using hinf_hd 0 h0_2
    have h2 := hasDerivAt_finset_sum (Finset.range J)
      (fun jq t => chargeSeries
        (fun κ' => P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2] (w + t • v_w)) ζ' * q⁻¹ ^ jq)
      (fun jq => chargeSeries
        (fun κ' => fderiv ℂ (P.formal jQ jq ![α 0, α 1, κ' 0, κ' 1, κ' 2]) w v_w) ζ' * q⁻¹ ^ jq) 0
      (fun jq _ => by
        have hd_s := ((hser jq).1 0 h0_4).differentiableAt.hasDerivAt
        rw [(hser jq).2] at hd_s
        exact hd_s.mul_const (q⁻¹ ^ jq))
    exact (h1.sub h2).deriv
  have hcauchy := norm_deriv_le_of_doubled_ball hη hg_diff
    (fun t ht => hb jQ q ζ' (w + t • v_w) hq hζ' (hw_mem w hw t (hsub_2_4 ht)) J hJ1 hJ2)
    (Metric.mem_ball_self hη)
  rw [hderiv0] at hcauchy
  calc ‖_‖ ≤ (C * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖))) / η := hcauchy
    _ = (C / η) * G ^ (jQ + 1) * (jQ.factorial : ℝ) * Real.exp (-(d * ‖q‖)) := by ring

def CapPiece.derivW {a d : ℕ} {radius : ℝ} {inner : Set ℂ}
    {room room' : Set (ComplexSpace a)} {spread cap δ_w : ℝ}
    (hr : 0 < radius) (_hsp : 0 < spread) (hδ_w : 0 < δ_w)
    (hroom : ∀ w ∈ room', Metric.ball w δ_w ⊆ room)
    (v_w : ComplexSpace a) (P : CapPiece a d radius inner room spread cap) :
    CapPiece a d radius inner room' spread cap where
  fringe j R q ζ w :=
    fderiv ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => P.fringe j R p.1 p.2.1 p.2.2)
      (q, ζ, w) (0, 0, v_w)
  formal jQ jq κ w := fderiv ℂ (P.formal jQ jq κ) w v_w
  infinite jQ α q ζ' w :=
    fderiv ℂ (fun p : ℂ × (Fin 3 → ℂ) × ComplexSpace a => P.infinite jQ α p.1 p.2.1 p.2.2)
      (q, ζ', w) (0, 0, v_w)
  fringe_analytic j R :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (0 : Fin 5 → ℂ), v_w)).comp_analyticOnNhd
      (P.fringe_analytic j R).fderiv).mono
      (fun p hp => ⟨hp.1, hp.2.1, hp.2.2.1, hroom p.2.2 hp.2.2.2.1 (Metric.mem_ball_self hδ_w),
        hp.2.2.2.2⟩)
  fringe_gevrey := by
    let η : ℝ := δ_w / (8 * (‖v_w‖ + 1))
    have hη : 0 < η := by dsimp [η]; positivity
    have hw_mem : ∀ w ∈ room', ∀ t ∈ Metric.ball (0 : ℂ) (4 * η), w + t • v_w ∈ room :=
      fun _ hw _ ht => derivW_mem hδ_w hroom v_w hw ht
    have hsub_2_4 : Metric.ball (0 : ℂ) (2 * η) ⊆ Metric.ball 0 (4 * η) :=
      Metric.ball_subset_ball (by linarith)
    obtain ⟨G, hG, hb⟩ := P.fringe_gevrey
    let K : ℝ := max 1 (1 / η)
    have hK1 : 1 ≤ K := le_max_left _ _
    refine ⟨K * G, by positivity, fun j R q ζ w hq hqR hζ hw hcap => ?_⟩
    have hfd := norm_fderiv_apply_le_of_ball
      (G := fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => P.fringe j R p.1 p.2.1 p.2.2)
      (p := (q, ζ, w)) (v := (0, 0, v_w)) hη
      (fun t ht => (P.fringe_analytic j R ((q, ζ, w) + t • ((0 : ℂ), (0 : Fin 5 → ℂ), v_w))
        ⟨by simpa using hq, by simpa using hqR, by simpa using hζ,
          by simpa using hw_mem w hw t (hsub_2_4 ht), by simpa using hcap⟩).differentiableAt)
      (fun t ht => hb j R _ _ _ (by simpa using hq) (by simpa using hqR)
        (by simpa using hζ) (by simpa using hw_mem w hw t (hsub_2_4 ht)) (by simpa using hcap))
    calc ‖_‖ ≤ G ^ (j + 1) * (j.factorial : ℝ) / η := hfd
      _ = (1 / η) * (G ^ (j + 1) * (j.factorial : ℝ)) := by ring
      _ ≤ K ^ (j + 1) * (G ^ (j + 1) * (j.factorial : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact (le_max_right 1 (1 / η)).trans (le_self_pow₀ hK1 (Nat.succ_ne_zero j))
      _ = (K * G) ^ (j + 1) * (j.factorial : ℝ) := by rw [mul_pow]; ring
  formal_analytic jQ jq κ :=
    ((ContinuousLinearMap.apply ℂ ℂ v_w).comp_analyticOnNhd
      (P.formal_analytic jQ jq κ).fderiv).mono
      (fun w hw => hroom w hw (Metric.mem_ball_self hδ_w))
  formal_bound := by
    let η : ℝ := δ_w / (8 * (‖v_w‖ + 1))
    have hη : 0 < η := by dsimp [η]; positivity
    have hw_mem : ∀ w ∈ room', ∀ t ∈ Metric.ball (0 : ℂ) (4 * η), w + t • v_w ∈ room :=
      fun _ hw _ ht => derivW_mem hδ_w hroom v_w hw ht
    have hsub_2_4 : Metric.ball (0 : ℂ) (2 * η) ⊆ Metric.ball 0 (4 * η) :=
      Metric.ball_subset_ball (by linarith)
    obtain ⟨G, hG, hb⟩ := P.formal_bound
    let K : ℝ := max 1 (1 / η)
    have hK1 : 1 ≤ K := le_max_left _ _
    refine ⟨K * G, by positivity, fun jQ jq κ w hw => ?_⟩
    have hfd := norm_fderiv_apply_le_of_ball (G := P.formal jQ jq κ) (p := w) (v := v_w) hη
      (fun t ht =>
        (P.formal_analytic jQ jq κ (w + t • v_w) (hw_mem w hw t (hsub_2_4 ht))).differentiableAt)
      (fun t ht => hb jQ jq κ _ (hw_mem w hw t (hsub_2_4 ht)))
    calc ‖fderiv ℂ (P.formal jQ jq κ) w v_w‖
        ≤ (G ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
            (2 * radius) ^ (∑ i, κ i)) / η := hfd
      _ = (1 / η) * (G ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
            (2 * radius) ^ (∑ i, κ i)) := by ring
      _ ≤ K ^ (jQ + jq + 1) * (G ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
            (2 * radius) ^ (∑ i, κ i)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact (le_max_right 1 (1 / η)).trans (le_self_pow₀ hK1 (Nat.succ_ne_zero _))
      _ = (K * G) ^ (jQ + jq + 1) * (jQ.factorial : ℝ) * (jq.factorial : ℝ) /
            (2 * radius) ^ (∑ i, κ i) := by rw [mul_pow]; ring
  inner_formal := capDerivW_inner_formal hr hδ_w hroom v_w P
  infinite_analytic jQ α :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (0 : Fin 3 → ℂ), v_w)).comp_analyticOnNhd
      (P.infinite_analytic jQ α).fderiv).mono
      (Set.prod_mono Subset.rfl
        (Set.prod_mono Subset.rfl (fun w hw => hroom w hw (Metric.mem_ball_self hδ_w))))
  infinite_anchor := capDerivW_infinite_anchor hr hδ_w hroom v_w P
  infinite_formal α := capDerivW_infinite_formal hr hδ_w hroom v_w P α


end WordJets

end Hilbert16.AdditiveB
