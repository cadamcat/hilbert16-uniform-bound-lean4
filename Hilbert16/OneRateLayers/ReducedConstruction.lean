import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ComparisonDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.ChargeStability
import Hilbert16.OneRateLayers.Pending.EndpointTransformBounds
import Hilbert16.OneRateLayers.Pending.OrderStability
import Hilbert16.OneRateLayers.Pending.ReducedInput
import Hilbert16.OneRateLayers.Pending.ReducedPath
import Hilbert16.OneRateLayers.ReducedSystemDefs
/-!
# Construction of the reduced system

For each charge budget the radius of the layer exponentials and the dummy
inverse-clock constant are chosen below the rooms of the input inverse, the
drift solution, the endpoint transform and the stability estimates. The input
is the holomorphic inverse of the input transform, the path the holomorphic
solution of the balanced drift.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N}

theorem reducedPolydisc_mono {ρ r : ℝ} {J J' : ℕ} (hJ : J ≤ J') (hr : 0 ≤ r) :
    reducedPolydisc ρ r J' ⊆ reducedPolydisc ρ r J := by
  rintro x ⟨h1, h2, h3⟩
  refine ⟨h1, h2, lt_of_lt_of_le h3 ?_⟩
  have hJr : (J : ℝ) ≤ J' := by exact_mod_cast hJ
  exact div_le_div_of_nonneg_left hr (by positivity) (by linarith)

theorem reducedPolydisc_norm {ρ r : ℝ} {J : ℕ} {x : ℂ × ℂ × ℂ} (hx : x ∈ reducedPolydisc ρ r J) :
    ‖x.2.2‖ * ((J : ℝ) + 1) < r := by
  have h := hx.2.2
  rwa [lt_div_iff₀ (by positivity)] at h

/-- Construction of the reduced system: fixed-side tails of the normalization
converge on the doubled amplitude box; the truncated transform and its state
derivative are small on a dummy inverse-clock disk of radius proportional to
`1 / J`, so the input transform has a holomorphic regular inverse; the
balanced drift has positive charge, so for small `Q` its solution stays in the
state room. The input inverse, the drift solution and the output transform
depend Lipschitz on the truncated data, which agree below the slow order and
below the charge budget. Source: `07-regular.tex:184–303,334–381,398–416`. -/
theorem exists_layerReducedSystem (Φ : LayerComplexPassage B) :
    Nonempty (LayerReducedSystem Φ) := by
  have hB := Φ.amplitude_small
  have hNs := N.state_positive
  have hNsR := N.state_inside
  have hA := B.amplitude_positive
  have hBp := B.parameter_positive
  have hpar := B.parameter_room
  have hparR : 16 * B.parameterRadius < R.parameterRadius :=
    lt_of_lt_of_le hpar (le_trans (min_le_right _ _) (min_le_left _ _))
  have hparN : 16 * B.parameterRadius < N.parameterRadius :=
    lt_of_lt_of_le hpar (le_trans (min_le_right _ _) (min_le_right _ _))
  choose ρI δI hρI hδI hI using fun K => exists_reducedInput B hB K
  choose ρP δP hρP hδP hP using fun K => exists_reducedPath B K
  choose ρ2 δ2 hρ2 hδ2 h2 using fun K => reducedTransform_endpoint_bounds B hB K
  choose ρ4 δ4 hρ4 hδ4 h4 using fun K => reduced_order_stability B hB K
  set rad : ℕ → ℝ := fun K => min (min (ρI K) (ρP K)) (min (ρ2 K) (min (ρ4 K) 1)) with hraddef
  set dum : ℕ → ℝ := fun K => min (min (δI K) (δP K)) (min (δ2 K) (min (δ4 K) 1)) with hdumdef
  have hrad : ∀ K, 0 < rad K := fun K =>
    lt_min (lt_min (hρI K) (hρP K)) (lt_min (hρ2 K) (lt_min (hρ4 K) one_pos))
  have hdum : ∀ K, 0 < dum K := fun K =>
    lt_min (lt_min (hδI K) (hδP K)) (lt_min (hδ2 K) (lt_min (hδ4 K) one_pos))
  have hradI : ∀ K, rad K ≤ ρI K := fun K => le_trans (min_le_left _ _) (min_le_left _ _)
  have hradP : ∀ K, rad K ≤ ρP K := fun K => le_trans (min_le_left _ _) (min_le_right _ _)
  have hrad2 : ∀ K, rad K ≤ ρ2 K := fun K => le_trans (min_le_right _ _) (min_le_left _ _)
  have hrad4 : ∀ K, rad K ≤ ρ4 K :=
    fun K => le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hrad1 : ∀ K, rad K ≤ 1 :=
    fun K => le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hdumI : ∀ K, dum K ≤ δI K := fun K => le_trans (min_le_left _ _) (min_le_left _ _)
  have hdumP : ∀ K, dum K ≤ δP K := fun K => le_trans (min_le_left _ _) (min_le_right _ _)
  have hdum2 : ∀ K, dum K ≤ δ2 K := fun K => le_trans (min_le_right _ _) (min_le_left _ _)
  have hdum4 : ∀ K, dum K ≤ δ4 K :=
    fun K => le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  -- inputs and paths
  choose u hu_an hu using fun K J => hI K J (rad K) (dum K) (hradI K) (hdumI K)
  choose y hy_an hy_cont hy using fun K J =>
    hP K J (rad K) (dum K) (hradP K) (hdumP K) (u K J) (hu_an K J) (fun x hx => (hu K J x hx).2)
  -- states of the path
  have hstates : ∀ K J p w, p ∈ reducedPolydisc (rad K) (dum K) J →
      w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius) →
      ∀ s ∈ Icc (0 : ℝ) 1, ‖y K J (p, w) s - (S.base.stateCenter : ℂ)‖ ≤ N.stateRadius := by
    intro K J p w hp hw s hs
    have h1 := (hy K J (p, w) ⟨hp, hw⟩ s hs).1
    have h2 := (hu K J (p, w) ⟨hp, hw⟩).2
    calc _ = ‖(y K J (p, w) s - u K J (p, w)) + (u K J (p, w) - (S.base.stateCenter : ℂ))‖ := by
          ring_nf
      _ ≤ ‖y K J (p, w) s - u K J (p, w)‖ + ‖u K J (p, w) - (S.base.stateCenter : ℂ)‖ :=
          norm_add_le _ _
      _ ≤ N.stateRadius := by linarith
  have hcontI : ∀ K J p w, p ∈ reducedPolydisc (rad K) (dum K) J →
      w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius) →
      ContinuousOn (y K J (p, w)) (Icc 0 1) := by
    intro K J p w hp hw
    exact (hy_cont K J).comp (s := Icc (0 : ℝ) 1) (f := fun σ : ℝ => ((p, w), σ))
      (continuous_const.prodMk continuous_id).continuousOn (fun σ hσ => ⟨⟨hp, hw⟩, hσ⟩)
  refine ⟨{
    radius := rad
    radius_positive := hrad
    radius_le_one := hrad1
    dummy := dum
    dummy_positive := hdum
    input := fun K J p w => u K J (p, w)
    path := fun K J p w s => y K J (p, w) s
    input_analytic := fun K J => hu_an K J
    path_analytic := fun K J s hs => hy_an K J s hs
    path_continuous := fun K J p w hp hw => hcontI K J p w hp hw
    input_equation := fun K J p w hp hw => (hu K J (p, w) ⟨hp, hw⟩).1
    path_equation := fun K J p w hp hw s hs => (hy K J (p, w) ⟨hp, hw⟩ s hs).2
    path_states := fun K J p w hp hw s hs => hstates K J p w hp hw s hs
    output_states := ?_
    value_order_consistent := ?_
    value_charge_consistent := ?_ }⟩
  · intro K J p w hp hw
    have hs1 := hstates K J p w hp hw 1 ⟨zero_le_one, le_refl _⟩
    have hroom : (1 : ℂ) ∈ layerTimeRoom (2 * N.timeRadius) :=
      ⟨1, ⟨zero_le_one, le_refl _⟩, by simp [N.time_positive]⟩
    have hT := (h2 K J w p.1 p.2.2 1 (y K J (p, w) 1) (y K J (p, w) 1) hw
      (lt_of_lt_of_le hp.1 (hrad2 K))
      (le_trans (le_of_lt (reducedPolydisc_norm hp)) (hdum2 K)) hroom
      (by rw [Metric.mem_ball, dist_eq_norm]; linarith)
      (by rw [Metric.mem_ball, dist_eq_norm]; linarith)
      (layerEndpointLeft S w p.1) (by simp)).1
    calc _ ≤ ‖y K J (p, w) 1 - (S.base.stateCenter : ℂ)‖ +
          ‖chargeTransform N K J ((1 : ℂ), y K J (p, w) 1, w.2.2.2) (layerEndpointLeft S w p.1)
            p.2.2‖ := by
          rw [show y K J (p, w) 1 + chargeTransform N K J ((1 : ℂ), y K J (p, w) 1, w.2.2.2)
              (layerEndpointLeft S w p.1) p.2.2 - (S.base.stateCenter : ℂ) =
            (y K J (p, w) 1 - (S.base.stateCenter : ℂ)) + chargeTransform N K J
              ((1 : ℂ), y K J (p, w) 1, w.2.2.2) (layerEndpointLeft S w p.1) p.2.2 by ring]
          exact norm_add_le _ _
      _ ≤ R.stateRadius / 2 := by linarith
  · intro K J J' hJ w hw
    obtain ⟨C, hC⟩ := h4 K J J' hJ w hw
    refine ⟨C, fun x hx => ?_⟩
    have hxJ : x ∈ reducedPolydisc (rad K) (dum K) J :=
      reducedPolydisc_mono hJ (hdum K).le hx
    exact hC x (lt_of_lt_of_le hx.1 (hrad4 K)) (lt_of_lt_of_le hx.2.1 (hrad4 K))
      (lt_of_lt_of_le (reducedPolydisc_norm hx) (hdum4 K))
      (u K J (x, w)) (u K J' (x, w)) (y K J (x, w)) (y K J' (x, w))
      (hu K J (x, w) ⟨hxJ, hw⟩).1 (hu K J' (x, w) ⟨hx, hw⟩).1
      (hcontI K J x w hxJ hw) (hcontI K J' x w hx hw)
      (fun s hs => (hy K J (x, w) ⟨hxJ, hw⟩ s hs).2) (fun s hs => (hy K J' (x, w) ⟨hx, hw⟩ s hs).2)
      (hstates K J x w hxJ hw) (hstates K J' x w hx hw)
  · intro K K' J hK w hw
    obtain ⟨ρ5, δ5, hρ5, hδ5, h5⟩ := reduced_charge_stability B hB hK
    obtain ⟨C, hC⟩ := h5 J w hw
    have hJ1 : (0 : ℝ) < (J : ℝ) + 1 := by positivity
    set ε : ℝ := min (min ρ5 (δ5 / ((J : ℝ) + 1))) (min (min (rad K) (rad K'))
      (min (dum K / ((J : ℝ) + 1)) (dum K' / ((J : ℝ) + 1)))) with hεdef
    have hε : 0 < ε := lt_min (lt_min hρ5 (div_pos hδ5 hJ1))
      (lt_min (lt_min (hrad K) (hrad K')) (lt_min (div_pos (hdum K) hJ1) (div_pos (hdum K') hJ1)))
    refine ⟨C, ε, hε, fun x h1 h2 h3 => ?_⟩
    have hε1 : ε ≤ ρ5 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hε2 : ε ≤ δ5 / ((J : ℝ) + 1) := le_trans (min_le_left _ _) (min_le_right _ _)
    have hε3 : ε ≤ rad K :=
      le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
    have hε4 : ε ≤ rad K' :=
      le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    have hε5 : ε ≤ dum K / ((J : ℝ) + 1) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hε6 : ε ≤ dum K' / ((J : ℝ) + 1) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have hxK : x ∈ reducedPolydisc (rad K) (dum K) J :=
      ⟨by linarith, by linarith, by linarith⟩
    have hxK' : x ∈ reducedPolydisc (rad K') (dum K') J :=
      ⟨by linarith, by linarith, by linarith⟩
    have hδx : ‖x.2.2‖ * ((J : ℝ) + 1) < δ5 := by
      have : ‖x.2.2‖ < δ5 / ((J : ℝ) + 1) := by linarith
      rwa [lt_div_iff₀ hJ1] at this
    exact hC x (by linarith) (by linarith) hδx
      (u K J (x, w)) (u K' J (x, w)) (y K J (x, w)) (y K' J (x, w))
      (hu K J (x, w) ⟨hxK, hw⟩).1 (hu K' J (x, w) ⟨hxK', hw⟩).1
      (hcontI K J x w hxK hw) (hcontI K' J x w hxK' hw)
      (fun s hs => (hy K J (x, w) ⟨hxK, hw⟩ s hs).2) (fun s hs => (hy K' J (x, w) ⟨hxK', hw⟩ s hs).2)
      (hstates K J x w hxK hw) (hstates K' J x w hxK' hw)

end Hilbert16.OneRateLayers
