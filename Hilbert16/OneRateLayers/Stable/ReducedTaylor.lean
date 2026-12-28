import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.PolydiscCauchy
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.JetSliceAnalytic
import Hilbert16.OneRateLayers.Pending.ReducedIndexSum
import Hilbert16.OneRateLayers.Pending.TripleRemainder
import Hilbert16.OneRateLayers.Pending.TripleVanishCharge
import Hilbert16.OneRateLayers.Pending.TripleVanishOrder
import Hilbert16.OneRateLayers.ReducedTaylor
import Hilbert16.OneRateLayers.Stable.PassageFields
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.OneRateLayers.Stable.ReducedDefs
import Hilbert16.OneRateLayers.TripleCoefficients
/-!
# Taylor expansion of the reduced endpoint family of a stable passage

The charge coefficients are the Taylor coefficients of the reduced endpoint
family in the endpoint damping, the clock-weighted damping and the inverse
clock, exactly as in the layer case. Cauchy estimates on the dummy
inverse-clock disk give the Gevrey-1 bounds; the Taylor remainders at the
actual values give the next charge and the optimal truncation error.
Source: `07-regular.tex:398–429`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

section StableSlices

variable {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B}

/-- The reduced endpoint family as a function on `ℂ³`. -/
def stableReducedSlice (V : StableReducedFamily Φ) (K J : ℕ) (w : StableBoundedPoint S) :
    ComplexSpace 3 → ℂ :=
  fun X => V.value K J (tripleMap X) w

theorem stableReducedSlice_joint_analytic (V : StableReducedFamily Φ) (K J : ℕ) :
    AnalyticOnNhd ℂ (fun z : ComplexSpace 3 × StableBoundedPoint S => V.value K J (tripleMap z.1) z.2)
      (reducedDomain (V.radius K) (V.dummy K) J ×ˢ
        stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)) := by
  intro z hz
  have hmem : (tripleMap z.1, z.2) ∈ reducedPolydisc (V.radius K) (V.dummy K) J ×ˢ
      stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius) :=
    ⟨hz.1, hz.2⟩
  have hL : AnalyticAt ℂ (fun z : ComplexSpace 3 × StableBoundedPoint S => (tripleMap z.1, z.2)) z :=
    (tripleMap.prodMap (ContinuousLinearMap.id ℂ (StableBoundedPoint S))).analyticAt z
  exact AnalyticAt.comp (g := Function.uncurry (V.value K J))
    (f := fun z : ComplexSpace 3 × StableBoundedPoint S => (tripleMap z.1, z.2)) (V.analytic K J _ hmem) hL

theorem stableReducedSlice_analytic (V : StableReducedFamily Φ) (K J : ℕ) {w : StableBoundedPoint S}
    (hw : w ∈ stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)) :
    AnalyticOnNhd ℂ (stableReducedSlice V K J w) (reducedDomain (V.radius K) (V.dummy K) J) := by
  intro X hX
  have h := stableReducedSlice_joint_analytic V K J (X, w) ⟨hX, hw⟩
  have hL : AnalyticAt ℂ (fun X : ComplexSpace 3 => (X, w)) X := analyticAt_id.prod analyticAt_const
  exact AnalyticAt.comp (g := fun z : ComplexSpace 3 × StableBoundedPoint S =>
    V.value K J (tripleMap z.1) z.2) (f := fun X : ComplexSpace 3 => (X, w)) h hL

theorem stableReducedSlice_bounded (V : StableReducedFamily Φ) (K J : ℕ) {w : StableBoundedPoint S}
    (hw : w ∈ stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius))
    {X : ComplexSpace 3} (hX : X ∈ reducedDomain (V.radius K) (V.dummy K) J) :
    ‖stableReducedSlice V K J w X‖ ≤ V.bound K :=
  V.bounded K J _ w hX hw

/-- Taylor coefficients of slow degree below both orders do not depend on the order. -/
theorem tripleCoefficient_stableReducedSlice_order (V : StableReducedFamily Φ) (K : ℕ) {J J' : ℕ}
    (hJ : J ≤ J') {w : StableBoundedPoint S}
    (hw : w ∈ stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius))
    {α : Fin 3 → ℕ} (hα : α 2 < J) :
    tripleCoefficient (stableReducedSlice V K J w) α = tripleCoefficient (stableReducedSlice V K J' w) α := by
  obtain ⟨C, hC⟩ := V.order_consistent K J J' hJ w hw
  have hρ := V.radius_positive K
  have hr := V.dummy_positive K
  set U := reducedDomain (V.radius K) (V.dummy K) J'
  have hsub : U ⊆ reducedDomain (V.radius K) (V.dummy K) J :=
    reducedDomain_mono le_rfl hr.le le_rfl hJ
  have h1 := (stableReducedSlice_analytic V K J hw).mono hsub
  have h2 := stableReducedSlice_analytic V K J' hw
  have hz := tripleCoefficient_eq_zero_of_order (f := fun X => stableReducedSlice V K J w X -
      stableReducedSlice V K J' w X) (h1.sub h2) hρ (by positivity : 0 < V.dummy K / (J' + 1))
      (fun y h0 h1 h2 => ⟨h0, h1, h2⟩) (fun y h0 h1 h2 => hC (tripleMap y) ⟨h0, h1, h2⟩) hα
  rw [tripleCoefficient_sub (isOpen_reducedDomain _ _ _) h1 h2
    (zero_mem_reducedDomain hρ hr J')] at hz
  exact sub_eq_zero.mp hz

/-- Taylor coefficients of low charge do not depend on the charge budget. -/
theorem tripleCoefficient_stableReducedSlice_charge (V : StableReducedFamily Φ) {K K' : ℕ} (hK : K ≤ K')
    (J : ℕ) {w : StableBoundedPoint S}
    (hw : w ∈ stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius))
    {α : Fin 3 → ℕ} (hα : α 0 + α 1 ≤ K) :
    tripleCoefficient (stableReducedSlice V K J w) α = tripleCoefficient (stableReducedSlice V K' J w) α := by
  obtain ⟨C, ε, hε, hC⟩ := V.charge_consistent K K' J hK w hw
  have hρ := lt_min (V.radius_positive K) (V.radius_positive K')
  have hr := lt_min (V.dummy_positive K) (V.dummy_positive K')
  set U := reducedDomain (min (V.radius K) (V.radius K')) (min (V.dummy K) (V.dummy K')) J
  have h1 : AnalyticOnNhd ℂ (stableReducedSlice V K J w) U := (stableReducedSlice_analytic V K J hw).mono
    (reducedDomain_mono (min_le_left _ _) hr.le (min_le_left _ _) le_rfl)
  have h2 : AnalyticOnNhd ℂ (stableReducedSlice V K' J w) U := (stableReducedSlice_analytic V K' J hw).mono
    (reducedDomain_mono (min_le_right _ _) hr.le (min_le_right _ _) le_rfl)
  have hδ : 0 < min (V.dummy K) (V.dummy K') / (J + 1) := by positivity
  set ε' := min ε (min (min (V.radius K) (V.radius K')) (min (V.dummy K) (V.dummy K') / (J + 1)))
  have hε' : 0 < ε' := lt_min hε (lt_min hρ hδ)
  have hε1 : ε' ≤ ε := min_le_left _ _
  have hε2 : ε' ≤ min (V.radius K) (V.radius K') := (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε' ≤ min (V.dummy K) (V.dummy K') / (J + 1) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hz := tripleCoefficient_eq_zero_of_charge (f := fun X => stableReducedSlice V K J w X -
      stableReducedSlice V K' J w X) (h1.sub h2) hε'
      (fun y h0 h1 h2 => ⟨h0.trans_le hε2, h1.trans_le hε2, h2.trans_le hε3⟩)
      (fun y h0 h1 h2 => hC (tripleMap y) (h0.trans_le hε1) (h1.trans_le hε1) (h2.trans_le hε1)) hα
  rw [tripleCoefficient_sub (isOpen_reducedDomain _ _ _) h1 h2
    (zero_mem_reducedDomain hρ hr J)] at hz
  exact sub_eq_zero.mp hz

/-- The charge coefficients of the reduced endpoint family. -/
def stableReducedCoefficient (V : StableReducedFamily Φ) (k l j : ℕ) (w : StableBoundedPoint S) : ℂ :=
  if l ≤ k then tripleCoefficient (stableReducedSlice V k (j + 1) w) ![k - l, l, j] else 0

theorem stableReducedCoefficient_eq (V : StableReducedFamily Φ) {K J : ℕ} {α : Fin 3 → ℕ}
    (hα : α ∈ reducedIndexSet K J) {w : StableBoundedPoint S}
    (hw : w ∈ stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)) :
    tripleCoefficient (stableReducedSlice V K J w) α = stableReducedCoefficient V (α 0 + α 1) (α 1) (α 2) w := by
  have hm : α 0 + α 1 ≤ K ∧ α 2 < J := (Finset.mem_filter.mp hα).2
  have hαe : (![α 0 + α 1 - α 1, α 1, α 2] : Fin 3 → ℕ) = α := by
    funext i
    fin_cases i <;> simp
  unfold stableReducedCoefficient
  rw [ite_cond_eq_true _ _ (eq_true (Nat.le_add_left _ _)), hαe,
    ← tripleCoefficient_stableReducedSlice_order V K (Nat.succ_le_of_lt hm.2) hw (Nat.lt_succ_self _),
    tripleCoefficient_stableReducedSlice_charge V hm.1 (α 2 + 1) hw le_rfl]

theorem stableReducedCoefficient_analytic (V : StableReducedFamily Φ) (k l j : ℕ) :
    AnalyticOnNhd ℂ (stableReducedCoefficient V k l j)
      (stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)) := by
  unfold stableReducedCoefficient
  split_ifs with h
  · have hO : IsOpen (reducedDomain (V.radius k) (V.dummy k) (j + 1) ×ˢ
        stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius)) :=
      (isOpen_reducedDomain _ _ _).prod (isOpen_stableBoundedBox_PassageFields S _ _)
    have hjet := analyticOnNhd_jet_slice hO (stableReducedSlice_joint_analytic V k (j + 1))
      ((List.finRange 3).flatMap fun i => List.replicate ((![k - l, l, j] : Fin 3 → ℕ) i) i) 0
    intro w hw
    have hmem : ((0 : ComplexSpace 3), w) ∈ reducedDomain (V.radius k) (V.dummy k) (j + 1) ×ˢ
        stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius) :=
      ⟨zero_mem_reducedDomain (V.radius_positive k) (V.dummy_positive k) _, hw⟩
    exact (hjet w hmem).div_const
  · exact analyticOnNhd_const

theorem stableReducedCoefficient_gevrey (V : StableReducedFamily Φ) (k : ℕ) :
    ∃ G : ℝ, 0 < G ∧ ∀ l j w,
      w ∈ stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius) →
        ‖stableReducedCoefficient V k l j w‖ ≤ G ^ (j + 1) * (j.factorial : ℝ) := by
  set ρ := V.radius k with hρdef
  set r := V.dummy k with hrdef
  set M := V.bound k with hMdef
  have hρ : 0 < ρ := V.radius_positive k
  have hr : 0 < r := V.dummy_positive k
  set A := max 1 (|M| * (2 / ρ) ^ k * Real.exp 2) with hAdef
  set Bc := max 1 (2 * Real.exp 1 / r) with hBdef
  have hA1 : 1 ≤ A := le_max_left _ _
  have hB1 : 1 ≤ Bc := le_max_left _ _
  refine ⟨A * Bc, by positivity, fun l j w hw => ?_⟩
  unfold stableReducedCoefficient
  split_ifs with hl
  · set α : Fin 3 → ℕ := ![k - l, l, j] with hαdef
    set rad : Fin 3 → ℝ := ![ρ / 2, ρ / 2, r / (2 * ((j : ℝ) + 2))] with hraddef
    have hrad : ∀ i, 0 < rad i := by
      intro i; fin_cases i <;> simp [rad] <;> positivity
    have hj2 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    have hsmall : r / (2 * ((j : ℝ) + 2)) < r / (((j + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      apply div_lt_div_of_pos_left hr (by positivity)
      linarith
    have hU : ∀ y : ComplexSpace 3, (∀ i, ‖y i - (0 : ComplexSpace 3) i‖ ≤ rad i) →
        y ∈ reducedDomain ρ r (j + 1) := by
      intro y hy
      have h0 := hy 0
      have h1 := hy 1
      have h2 := hy 2
      simp only [Pi.zero_apply, sub_zero, rad, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
      exact ⟨by linarith, by linarith, lt_of_le_of_lt h2 hsmall⟩
    have hc := Hilbert16.MixedLayers.norm_complexProfileJet_div_factorial_le
      (stableReducedSlice_analytic V k (j + 1) hw) hrad hU
      (fun y hy => stableReducedSlice_bounded V k (j + 1) hw (hU y hy)) α
    have hprod : ∏ i, (rad i)⁻¹ ^ α i = (2 / ρ) ^ k * (2 * ((j : ℝ) + 2) / r) ^ j := by
      rw [Fin.prod_univ_three]
      simp only [rad, α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, inv_div]
      rw [← pow_add, Nat.sub_add_cancel hl]
    have hfact : ((j : ℝ) + 2) ^ j ≤ Real.exp ((j : ℝ) + 2) * (j.factorial : ℝ) := by
      have h := Real.pow_div_factorial_le_exp (x := (j : ℝ) + 2) hj2.le j
      have hf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
      rw [div_le_iff₀ hf] at h
      exact h
    have hexp : Real.exp ((j : ℝ) + 2) = Real.exp 1 ^ j * Real.exp 2 := by
      rw [Real.exp_add, ← Real.exp_nat_mul, mul_one]
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (stableReducedSlice_bounded V k (j + 1) hw
      (zero_mem_reducedDomain hρ hr (j + 1)) (X := 0))
    have hmain : ‖tripleCoefficient (stableReducedSlice V k (j + 1) w) α‖ ≤
        (|M| * (2 / ρ) ^ k * Real.exp 2) * (2 * Real.exp 1 / r) ^ j * (j.factorial : ℝ) := by
      unfold tripleCoefficient
      refine hc.trans ?_
      rw [hprod, abs_of_nonneg hM0]
      have h2 : (2 * ((j : ℝ) + 2) / r) ^ j ≤ (2 * Real.exp 1 / r) ^ j * Real.exp 2 *
          (j.factorial : ℝ) := by
        rw [div_pow, mul_pow, div_pow, mul_pow]
        have hrj : 0 < r ^ j := by positivity
        rw [div_le_iff₀ hrj]
        calc 2 ^ j * ((j : ℝ) + 2) ^ j ≤ 2 ^ j * (Real.exp ((j : ℝ) + 2) * (j.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left hfact (by positivity)
          _ = 2 ^ j * Real.exp 1 ^ j / r ^ j * Real.exp 2 * (j.factorial : ℝ) * r ^ j := by
              rw [hexp]; field_simp
      calc M * ((2 / ρ) ^ k * (2 * ((j : ℝ) + 2) / r) ^ j)
          ≤ M * ((2 / ρ) ^ k * ((2 * Real.exp 1 / r) ^ j * Real.exp 2 * (j.factorial : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity)) hM0
        _ = M * (2 / ρ) ^ k * Real.exp 2 * (2 * Real.exp 1 / r) ^ j * (j.factorial : ℝ) := by ring
    refine hmain.trans ?_
    have hf0 : (0 : ℝ) ≤ j.factorial := by positivity
    have h1 : |M| * (2 / ρ) ^ k * Real.exp 2 ≤ A ^ (j + 1) :=
      (le_max_right _ _).trans (le_self_pow₀ hA1 (Nat.succ_ne_zero j))
    have h2 : (2 * Real.exp 1 / r) ^ j ≤ Bc ^ (j + 1) :=
      (pow_le_pow_left₀ (by positivity) (le_max_right _ _) j).trans
        (pow_le_pow_right₀ hB1 (Nat.le_succ j))
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity)) hf0
  · rw [norm_zero]
    positivity

theorem stableReducedTaylor_sum_eq (V : StableReducedFamily Φ) {w : StableBoundedPoint S}
    (hw : w ∈ stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius))
    (K J : ℕ) (q : ℂ) :
    ∑ α ∈ reducedIndexSet K J, tripleCoefficient (stableReducedSlice V K J w) α *
        ∏ i, (![Complex.exp (-q), q * Complex.exp (-q), q⁻¹] : ComplexSpace 3) i ^ α i =
      stableTripleChargeSum (stableReducedCoefficient V) K J q w := by
  rw [Finset.sum_congr rfl (fun α hα => by rw [stableReducedCoefficient_eq V hα hw])]
  refine (reducedIndexSet_sum (fun k l j => stableReducedCoefficient V k l j w)
    (Complex.exp (-q)) q q⁻¹ K J).trans ?_
  unfold stableTripleChargeSum
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [← Complex.exp_nat_mul]
  ring_nf

theorem stableReducedCoefficient_remainder (V : StableReducedFamily Φ) (K : ℕ) :
    ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
      ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
      ∃ threshold slope decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ q ∈ clockSector threshold slope,
        ∀ w ∈ stableBoundedBox S B.inputRadius B.parameterRadius,
        ∀ J : ℕ, proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
          ‖Φ.output q w - stableTripleChargeSum (stableReducedCoefficient V) K J q w‖ ≤
            constant * ((1 + ‖q‖) ^ constant * ‖Complex.exp (-q)‖ ^ (K + 1) +
              Real.exp (-(decay * ‖q‖))) := by
  obtain ⟨p₀, hp₀, hcmp⟩ := V.comparison K
  obtain ⟨c, hc, hc2, hrem⟩ := exists_tripleTaylor_remainder
  have hρ : 0 < V.radius K := V.radius_positive K
  have hr : 0 < V.dummy K := V.dummy_positive K
  refine ⟨min p₀ (c * V.dummy K / 4), lt_min hp₀ (by positivity), ?_⟩
  intro pr hprop hpr
  obtain ⟨T₁, s₁, d₁, C₁, hd₁, hC₁, hcomp⟩ := hcmp pr hprop (hpr.trans (min_le_left _ _))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd₂ : 0 < pr * Real.log 2 / 2 := by positivity
  refine ⟨max (max T₁ 1) (max (4 / (V.radius K * c)) (4 / (V.dummy K * c))), max s₁ 2,
    min d₁ (pr * Real.log 2 / 2),
    max C₁ ((K : ℝ) + 1) + 8 * |V.bound K| * ((2 / V.radius K) ^ (K + 1) + 1) + 1,
    lt_min hd₁ hd₂, by positivity, ?_⟩
  intro q hq w hw J hJ1 hJ2
  have hI := B.input_positive
  have hPr := B.parameter_positive
  have hw2 : w ∈ stableBoundedBox S (2 * B.inputRadius) (2 * B.parameterRadius) :=
    ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hT1 : 1 ≤ max (max T₁ 1) (max (4 / (V.radius K * c)) (4 / (V.dummy K * c))) :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hre : q.re ≤ ‖q‖ := Complex.re_le_norm q
  have hqT : max (max T₁ 1) (max (4 / (V.radius K * c)) (4 / (V.dummy K * c))) < ‖q‖ :=
    lt_of_lt_of_le hq.1 hre
  have hq1 : 1 < ‖q‖ := lt_of_le_of_lt hT1 hqT
  have hq0 : 0 < ‖q‖ := by linarith
  have hqρ : 4 / (V.radius K * c) < ‖q‖ :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hqT
  have hqr : 4 / (V.dummy K * c) < ‖q‖ :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hqT
  have hlog : 0 ≤ Real.log ‖q‖ := Real.log_nonneg hq1.le
  have hq₁ : q ∈ clockSector T₁ s₁ := by
    refine ⟨lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hq.1, ?_⟩
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog) hq.2
  have hE1 := hcomp q hq₁ w hw J hJ1 hJ2
  have hP2 : ‖q‖ ^ 2 * ‖Complex.exp (-q)‖ ≤ 1 := sq_mul_norm_exp_neg_le hq hT1 (le_max_right _ _)
  obtain ⟨hsv, hsvc, hxvc⟩ := reduced_actual_small hρ hr hc (hpr.trans (min_le_right _ _)) hq0 hq1.le hP2 hqρ hqr hJ2
  -- the Taylor remainder of the reduced family
  have hJ0 : (0 : ℝ) < (J : ℝ) + 1 := by positivity
  have hrad : ∀ i, 0 < (![V.radius K / 2, V.radius K / 2,
      V.dummy K / (2 * ((J : ℝ) + 1))] : Fin 3 → ℝ) i := by
    intro i; fin_cases i <;> simp <;> positivity
  have hU : ∀ z : ComplexSpace 3, (∀ i, ‖z i‖ ≤ (![V.radius K / 2, V.radius K / 2,
      V.dummy K / (2 * ((J : ℝ) + 1))] : Fin 3 → ℝ) i) →
      z ∈ reducedDomain (V.radius K) (V.dummy K) J := by
    intro z hz
    have h0 := hz 0
    have h1 := hz 1
    have h2 := hz 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at h0 h1 h2
    refine ⟨by linarith, by linarith, lt_of_le_of_lt h2 ?_⟩
    apply div_lt_div_of_pos_left hr hJ0
    linarith
  have hsv' : ‖(![Complex.exp (-q), q * Complex.exp (-q), q⁻¹] : ComplexSpace 3) 0‖ /
        (![V.radius K / 2, V.radius K / 2, V.dummy K / (2 * ((J : ℝ) + 1))] : Fin 3 → ℝ) 0 +
      ‖(![Complex.exp (-q), q * Complex.exp (-q), q⁻¹] : ComplexSpace 3) 1‖ /
        (![V.radius K / 2, V.radius K / 2, V.dummy K / (2 * ((J : ℝ) + 1))] : Fin 3 → ℝ) 1 =
      2 / V.radius K * ((1 + ‖q‖) * ‖Complex.exp (-q)‖) := hsv
  have hxv' : ‖(![Complex.exp (-q), q * Complex.exp (-q), q⁻¹] : ComplexSpace 3) 2‖ /
        (![V.radius K / 2, V.radius K / 2, V.dummy K / (2 * ((J : ℝ) + 1))] : Fin 3 → ℝ) 2 ≤ c :=
    hxvc
  have hE2 := hrem (stableReducedSlice V K J w) (reducedDomain (V.radius K) (V.dummy K) J) _ (V.bound K)
    hrad (stableReducedSlice_analytic V K J hw2) hU
    (fun z hz => stableReducedSlice_bounded V K J hw2 (hU z hz)) K J
    ![Complex.exp (-q), q * Complex.exp (-q), q⁻¹] (hsv'.le.trans hsvc) hxv'
  rw [stableReducedTaylor_sum_eq V hw2 K J q] at hE2
  have hval : stableReducedSlice V K J w ![Complex.exp (-q), q * Complex.exp (-q), q⁻¹] =
      V.value K J (Complex.exp (-q), q * Complex.exp (-q), q⁻¹) w := rfl
  rw [hval] at hE2
  have hx0 : 0 ≤ ‖(![Complex.exp (-q), q * Complex.exp (-q), q⁻¹] : ComplexSpace 3) 2‖ /
      (![V.radius K / 2, V.radius K / 2, V.dummy K / (2 * ((J : ℝ) + 1))] : Fin 3 → ℝ) 2 :=
    div_nonneg (norm_nonneg _) (hrad 2).le
  have hs0 : 0 ≤ ‖(![Complex.exp (-q), q * Complex.exp (-q), q⁻¹] : ComplexSpace 3) 0‖ /
        (![V.radius K / 2, V.radius K / 2, V.dummy K / (2 * ((J : ℝ) + 1))] : Fin 3 → ℝ) 0 +
      ‖(![Complex.exp (-q), q * Complex.exp (-q), q⁻¹] : ComplexSpace 3) 1‖ /
        (![V.radius K / 2, V.radius K / 2, V.dummy K / (2 * ((J : ℝ) + 1))] : Fin 3 → ℝ) 1 :=
    add_nonneg (div_nonneg (norm_nonneg _) (hrad 0).le) (div_nonneg (norm_nonneg _) (hrad 1).le)
  have hxJ := pow_le_exp_of_half hx0 (hxv'.trans hc2) hJ1
  have hfin := charge_error_assembly (E₁ := ‖Φ.output q w -
      V.value K J (Complex.exp (-q), q * Complex.exp (-q), q⁻¹) w‖) (t := 1 + ‖q‖)
    (d₂ := pr * Real.log 2 / 2) hρ (by linarith)
    (norm_nonneg _) hs0 hx0
    (by rw [add_sub_cancel_left]; exact hE1) hE2 hsv' (by rw [add_sub_cancel_left]; exact hxJ) hC₁
  simp only [add_sub_cancel_left] at hfin
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans hfin

end StableSlices

end Hilbert16.OneRateLayers
