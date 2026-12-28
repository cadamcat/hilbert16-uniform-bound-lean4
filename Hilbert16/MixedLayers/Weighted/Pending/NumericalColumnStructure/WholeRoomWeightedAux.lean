import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ExactZeroCharts.ComplexJetCauchy
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.JetProductBound
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.WholeRoomWeightedLog
import Hilbert16.MixedLayers.Weighted.Pending.WeightJetBound
import Hilbert16.MixedLayers.Weighted.Pending.WeightedValueLocal
import Hilbert16.MixedLayers.Weighted.Raw
import Hilbert16.OneRateLayers.FlagPresentation
/-!
# Cauchy product jet bounds for weighted values on bin annuli

Source: `08-mixed.tex:664–675,1138–1225`; `04-calculus.tex:90–158,245–313`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

private theorem weightedAux_jet_eqOn_open {d : ℕ} {f g : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hfg : EqOn f g U) :
    ∀ (v : List (ComplexDerivativeSlot d)) (x : ComplexSpace d), x ∈ U →
      complexIndependentJet v f x = complexIndependentJet v g x := by
  intro v
  induction v with
  | nil => intro x hx; exact hfg hx
  | cons _ v ih =>
    intro x hx
    have hnear : complexIndependentJet v f =ᶠ[𝓝 x] complexIndependentJet v g := by
      filter_upwards [hU.mem_nhds hx] with y hy using ih y hy
    simp only [complexIndependentJet]; rw [hnear.fderiv_eq]

private theorem weightedAux_jet_smooth {d : ℕ} {f : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
    ∀ v : List (ComplexDerivativeSlot d), ContDiffOn ℝ (⊤ : ℕ∞) (complexIndependentJet v f) U := by
  intro v
  induction v with
  | nil => exact hf
  | cons _ _ ih => exact (ih.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

private theorem weightedAux_jet_finsum {d : ℕ} {ι : Type} (S : Finset ι)
    (f : ι → ComplexSpace d → ℂ) (U : Set (ComplexSpace d)) (hU : IsOpen U)
    (hsmooth : ∀ a ∈ S, ContDiffOn ℝ (⊤ : ℕ∞) (f a) U) :
    ∀ (v : List (ComplexDerivativeSlot d)) (x : ComplexSpace d), x ∈ U →
      complexIndependentJet v (fun y => ∑ a ∈ S, f a y) x =
        ∑ a ∈ S, complexIndependentJet v (f a) x := by
  intro v
  induction v with
  | nil => intro _ _; rfl
  | cons slot v ih =>
    intro x hx
    have hnear : complexIndependentJet v (fun y => ∑ a ∈ S, f a y) =ᶠ[𝓝 x]
        fun y => ∑ a ∈ S, complexIndependentJet v (f a) y := by
      filter_upwards [hU.mem_nhds hx] with y hy using ih y hy
    have hdiff : ∀ a ∈ S, DifferentiableAt ℝ (complexIndependentJet v (f a)) x := fun a ha =>
      ((weightedAux_jet_smooth hU (hsmooth a ha) v).contDiffAt
        (hU.mem_nhds hx)).differentiableAt (by simp)
    simp only [complexIndependentJet]
    rw [hnear.fderiv_eq, fderiv_fun_sum hdiff]
    exact ContinuousLinearMap.sum_apply _ _ _

private theorem weightedAux_cauchy_short_words {d : ℕ} {f : ComplexSpace d → ℂ}
    {x₀ : ComplexSpace d} {R M : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    (hana : AnalyticOnNhd ℂ f (Metric.ball x₀ R))
    (hbnd : ∀ x ∈ Metric.ball x₀ R, ‖f x‖ ≤ M) (N : ℕ) :
    ∀ v : List (ComplexDerivativeSlot d), v.length ≤ N →
      ‖complexIndependentJet v f x₀‖ ≤ max 1 M * (((N : ℝ) + 1) / R) ^ N := by
  intro v hv
  let M₁ := max 1 M
  let δ : ℝ := R / ((N : ℝ) + 1)
  let Q : ℝ := ((N : ℝ) + 1) / R
  have hM1 : 0 ≤ M₁ := zero_le_one.trans (le_max_left _ _)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hQ : 1 ≤ Q := by
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    dsimp [Q]; rw [one_le_div hR]; linarith
  have hlen : (v.length : ℝ) ≤ N := Nat.cast_le.mpr hv
  have hshare : (v.length : ℝ) * δ < R := by
    have hfrac : (v.length : ℝ) / ((N : ℝ) + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    calc (v.length : ℝ) * δ = R * ((v.length : ℝ) / ((N : ℝ) + 1)) := by dsimp [δ]; field_simp
      _ < R * 1 := mul_lt_mul_of_pos_left hfrac hR
      _ = R := mul_one R
  have hcenter : x₀ ∈ Metric.ball x₀ (R - (v.length : ℝ) * δ) := by
    rw [Metric.mem_ball, dist_self]; exact sub_pos.mpr hshare
  have hjet := Hilbert16.ExactZeroCharts.complexIndependentJet_bound_of_ball hana
    (fun x hx => (hbnd x hx).trans (le_max_right 1 M)) v hδ hcenter
  have hinv : δ⁻¹ = Q := by dsimp [δ, Q]; field_simp
  have hfirst : ‖complexIndependentJet v f x₀‖ ≤ M₁ * Q ^ v.length := by
    simpa only [div_eq_mul_inv, ← inv_pow, hinv] using hjet
  exact hfirst.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ hv) hM1)

theorem MixedWeightedChart.exists_weightedValue_cauchyFactor (X : MixedWeightedChart word A)
    (N : ℕ) :
    ∃ Cj : ℝ, 1 ≤ Cj ∧ ∀ ν (hν : 0 ≤ ν) stage (j : Fin m) (α : Space j.val) (p : ℤ)
      (x₀ : ComplexSpace (n + k)) (r : ℝ), 0 < r → r ≤ 1 →
      ∀ U : Set (ComplexSpace (n + k)), IsOpen U → x₀ ∈ U → U ⊆ Metric.ball x₀ r →
        U ⊆ X.binAnnulus p →
        (∀ q ∈ ({p - 1, p, p + 1} : Finset ℤ),
          AnalyticOnNhd ℂ ((X.rawPres ν hν stage q).extract j.val j.isLt.le α) (Metric.ball x₀ r)) →
        ∀ Mext : ℝ, (∀ q ∈ ({p - 1, p, p + 1} : Finset ℤ), ∀ x ∈ Metric.ball x₀ r,
          ‖(X.rawPres ν hν stage q).extract j.val j.isLt.le α x‖ ≤ Mext) →
        ∀ g : ComplexSpace (n + k) → ℂ, AnalyticOnNhd ℂ g (Metric.ball x₀ r) →
          (∀ x ∈ Metric.ball x₀ r, binModulus X.extension X.binNode x = Real.exp (g x).re) →
          (∀ x ∈ Metric.ball x₀ r, ‖g x - g x₀‖ ≤ 1) →
          ∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ N →
            ‖complexIndependentJet v (X.weightedValue ν hν stage j.val j.isLt.le α) x₀‖ ≤
              Cj * max 1 Mext * (r⁻¹) ^ (2 * N) := by
  classical
  let Vs : Finset (List (ComplexDerivativeSlot (n + k))) :=
    (List.finite_length_le (ComplexDerivativeSlot (n + k)) N).toFinset
  have hnil : ([] : List (ComplexDerivativeSlot (n + k))) ∈ Vs := by simp [Vs]
  let Bof := fun v : List (ComplexDerivativeSlot (n + k)) =>
    Classical.choose (MixedWeightedChart.jet_mul_bound (n := n) (k := k) v)
  let B := Vs.sup' ⟨[], hnil⟩ Bof
  have hB0 : 0 ≤ B :=
    (Classical.choose_spec (MixedWeightedChart.jet_mul_bound (n := n) (k := k) [])).1.trans
      (Finset.le_sup' Bof hnil)
  let CwOf := fun v => Classical.choose (X.weight_jet_bound v)
  let Cw := Vs.sup' ⟨[], hnil⟩ CwOf
  have hCw0 : 0 ≤ Cw := (Classical.choose_spec (X.weight_jet_bound [])).1.trans
    (Finset.le_sup' CwOf hnil)
  let Cj : ℝ := max 1 (3 * B * Cw * ((N : ℝ) + 1) ^ N)
  refine ⟨Cj, le_max_left _ _, ?_⟩
  intro ν hν stage j α p x₀ r hr hr1 U hU hx₀U hUball hBinU hAna Mext hBnd g hga hmod hosc v hv
  let Sbin : Finset ℤ := {p - 1, p, p + 1}
  let f : ℤ → ComplexSpace (n + k) → ℂ := fun q y =>
    (X.weight q y : ℂ) * (X.rawPres ν hν stage q).extract j.val j.isLt.le α y
  have hsumEq : EqOn (X.weightedValue ν hν stage j.val j.isLt.le α) (fun y => ∑ q ∈ Sbin, f q y) U :=
    fun y hy => X.weightedValue_eq_sum ν hν stage j.val j.isLt.le α p (hBinU hy)
  have hWS : ∀ q, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (X.weight q y : ℂ)) U := fun q =>
    (X.contDiffOn_weight_binAnnulus q p).mono hBinU
  have hES : ∀ q ∈ Sbin, ContDiffOn ℝ (⊤ : ℕ∞)
      ((X.rawPres ν hν stage q).extract j.val j.isLt.le α) U := fun q hq =>
    (((hAna q hq).mono hUball).restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace
  have htermS : ∀ q ∈ Sbin, ContDiffOn ℝ (⊤ : ℕ∞) (f q) U := fun q hq => (hWS q).mul (hES q hq)
  have hwBound : ∀ q : ℤ, ∀ u : List (ComplexDerivativeSlot (n + k)), u.length ≤ v.length →
      ‖complexIndependentJet u (fun y => (X.weight q y : ℂ)) x₀‖ ≤ Cw / r ^ N := fun q u hu => by
    have huN := hu.trans hv
    have huVs : u ∈ Vs := by simp [Vs, huN]
    have hraw := (Classical.choose_spec (X.weight_jet_bound u)).2 q x₀ r g hr hr1 hga hmod hosc
    exact hraw.trans ((div_le_div_of_nonneg_right (Finset.le_sup' CwOf huVs)
      (pow_nonneg hr.le _)).trans (div_le_div_of_nonneg_left hCw0 (pow_pos hr N)
        (pow_le_pow_of_le_one hr.le hr1 huN)))
  let Mg : ℝ := max 1 Mext * (((N : ℝ) + 1) / r) ^ N
  have heBound : ∀ q ∈ Sbin, ∀ u : List (ComplexDerivativeSlot (n + k)), u.length ≤ v.length →
      ‖complexIndependentJet u ((X.rawPres ν hν stage q).extract j.val j.isLt.le α) x₀‖ ≤ Mg :=
    fun q hq u hu => weightedAux_cauchy_short_words hr hr1 (hAna q hq) (hBnd q hq) N u (hu.trans hv)
  have hvVs : v ∈ Vs := by simp [Vs, hv]
  have hBv : Bof v ≤ B := Finset.le_sup' Bof hvVs
  have hcard : (Sbin.card : ℝ) ≤ 3 := by
    have h1 : p - 1 ≠ p := by omega
    have h2 : p - 1 ≠ p + 1 := by omega
    have h3 : p ≠ p + 1 := by omega
    exact_mod_cast (by simp [Sbin, h1, h2, h3] : Sbin.card ≤ 3)
  rw [weightedAux_jet_eqOn_open hU hsumEq v x₀ hx₀U,
    weightedAux_jet_finsum Sbin f U hU htermS v x₀ hx₀U]
  have hsumLe : ‖∑ q ∈ Sbin, complexIndependentJet v (f q) x₀‖ ≤
      3 * B * (Cw / r ^ N) * Mg := by
    calc ‖∑ q ∈ Sbin, complexIndependentJet v (f q) x₀‖
        ≤ ∑ q ∈ Sbin, ‖complexIndependentJet v (f q) x₀‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ Sbin, B * (Cw / r ^ N) * Mg := Finset.sum_le_sum fun q hq => by
          have hm : ‖complexIndependentJet v (f q) x₀‖ ≤ Bof v * (Cw / r ^ N) * Mg :=
            (Classical.choose_spec
              (MixedWeightedChart.jet_mul_bound (n := n) (k := k) v)).2
              (fun y => (X.weight q y : ℂ)) ((X.rawPres ν hν stage q).extract j.val j.isLt.le α)
              x₀ U (Cw / r ^ N) Mg hU hx₀U (hWS q) (hES q hq) (hwBound q) (heBound q hq)
          have h1 : 0 ≤ (Cw / r ^ N) * Mg := by dsimp [Mg]; positivity
          calc ‖complexIndependentJet v (f q) x₀‖
              ≤ Bof v * (Cw / r ^ N) * Mg := hm
            _ = Bof v * ((Cw / r ^ N) * Mg) := mul_assoc _ _ _
            _ ≤ B * ((Cw / r ^ N) * Mg) := mul_le_mul_of_nonneg_right hBv h1
            _ = B * (Cw / r ^ N) * Mg := (mul_assoc _ _ _).symm
      _ = (Sbin.card : ℝ) * (B * (Cw / r ^ N) * Mg) := by simp [Finset.sum_const]
      _ ≤ 3 * (B * (Cw / r ^ N) * Mg) :=
          mul_le_mul_of_nonneg_right hcard (by dsimp [Mg]; positivity)
      _ = 3 * B * (Cw / r ^ N) * Mg := by ring
  have hrewrite : 3 * B * (Cw / r ^ N) * Mg =
      (3 * B * Cw * ((N : ℝ) + 1) ^ N) * max 1 Mext * (r⁻¹) ^ (2 * N) := by
    dsimp [Mg]
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow, ← inv_pow, two_mul, pow_add]
    ring
  rw [hrewrite] at hsumLe
  exact hsumLe.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right 1 _) (zero_le_one.trans (le_max_left 1 Mext)))
    (by positivity))

end Hilbert16.MixedLayers
