import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.EarlierCollar1
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.EarlierCollar2
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-!
# EarlierCollar

Source: 03-separation.tex:1065–1102; 02-flags.tex:581–597,672–690,735–760.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
open Classical Set Filter Asymptotics Hilbert16.Blueprint
open scoped Topology BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {P : FreePath F}

theorem ec_leading_derivative (G : AngularGeometry P) {M : ℝ}
    (hM : ∀ i u, G.commonStart < u → |deriv (fun v => P.referenceBackground v i) u| ≤ M)
    {i : Fin m} (hi : i ∉ Set.range F.freeNode) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ u in atTop,
      ∑ l, |F.coefficient i l| * (Real.exp (P.referenceLog l u) * P.rate l u) ≤
        K * P.rate i u := by
  have hm : 0 < m := by have hlt := i.isLt; omega
  let j0 : Fin m := ⟨0, hm⟩
  obtain ⟨j₀, -, hc, hzero⟩ := F.leading i hi
  set c := F.coefficient i j₀
  set S := ∑ l, |F.coefficient i l|
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hcS : c ≤ S := by
    have := Finset.single_le_sum (f := fun l => |F.coefficient i l|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j₀)
    exact ((abs_of_pos hc).symm).le.trans this
  set ε := c / (2 * (S + 1))
  have hε : 0 < ε := by positivity
  have hεS : S * ε ≤ c / 2 := by
    have hfrac : S / (S + 1) ≤ 1 := by
      rw [div_le_one (by linarith : (0 : ℝ) < S + 1)]
      linarith
    calc S * ε
        = S * (c / (2 * (S + 1))) := by rfl
      _ = c / 2 * (S / (S + 1)) := by field_simp
      _ ≤ c / 2 * 1 := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = c / 2 := by ring
  have hε1 : ε ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  refine ⟨4 * S / c, by positivity, ?_⟩
  have hgap : ∀ᶠ u in atTop, ∀ l, j₀ < l →
      Real.exp (P.referenceLog l u) ≤ ε * Real.exp (P.referenceLog j₀ u) := by
    rw [eventually_all]
    intro l
    by_cases hl : j₀ < l
    · filter_upwards [(G.gap_diverges j₀ l hl).eventually_ge_atTop (Real.log (1 / ε))] with u hu _
      have h1 : Real.exp (P.referenceLog l u - P.referenceLog j₀ u) ≤ ε := by
        calc Real.exp (P.referenceLog l u - P.referenceLog j₀ u)
            ≤ Real.exp (-Real.log (1 / ε)) := Real.exp_le_exp.mpr (by linarith)
          _ = ε := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
      calc Real.exp (P.referenceLog l u)
          = Real.exp (P.referenceLog l u - P.referenceLog j₀ u) *
              Real.exp (P.referenceLog j₀ u) := by rw [← Real.exp_add]; ring_nf
        _ ≤ ε * Real.exp (P.referenceLog j₀ u) := by gcongr
    · exact Filter.Eventually.of_forall (fun _ h => absurd h hl)
  filter_upwards [hgap, (G.rate_diverges j₀).eventually_ge_atTop (4 * M / c),
    eventually_gt_atTop G.commonStart, eventually_gt_atTop P.start] with u hgu hAu hus hPs
  have hpos : ∀ l, 1 < P.referenceLog l u ∧ 0 < P.rate l u := fun l =>
    ⟨G.reference_positive true j0 l u (by rwa [G.common_start]),
      G.rates_positive true l u (by rwa [G.common_start])⟩
  set A := Real.exp (P.referenceLog j₀ u) * P.rate j₀ u
  have hA0 : 0 < A := mul_pos (Real.exp_pos _) (hpos j₀).2
  have hAge : 4 * M / c ≤ A := by
    have : P.rate j₀ u ≤ A :=
      le_mul_of_one_le_left (hpos j₀).2.le (Real.one_le_exp (by linarith [(hpos j₀).1]))
    linarith
  have hterm : ∀ l, l ≠ j₀ → F.coefficient i l ≠ 0 →
      Real.exp (P.referenceLog l u) * P.rate l u ≤ ε * A := by
    intro l hl hcl
    have hjl : j₀ < l := by
      rcases lt_or_gt_of_ne hl with h | h
      · exact absurd (hzero l h) hcl
      · exact h
    have hr := G.real_rate_order true j0 j₀ l u (by rwa [G.common_start]) hjl
    calc Real.exp (P.referenceLog l u) * P.rate l u
        ≤ (ε * Real.exp (P.referenceLog j₀ u)) * P.rate j₀ u :=
          mul_le_mul (hgu l hjl) hr.le (hpos l).2.le (by positivity)
      _ = ε * A := by ring
  have hupper : ∑ l, |F.coefficient i l| * (Real.exp (P.referenceLog l u) * P.rate l u) ≤
      S * A := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro l _
    by_cases hcl : F.coefficient i l = 0
    · simp [hcl]
    · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      by_cases hl : l = j₀
      · rw [hl]
      · exact (hterm l hl hcl).trans (by nlinarith)
  have hlower : c * A / 4 ≤ P.rate i u := by
    rw [ec_rate_eq_of_dependent hi hPs]
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun l => F.coefficient i l * (Real.exp (P.referenceLog l u) * P.rate l u))
      (Finset.mem_univ j₀)
    have hrest : -(S * (ε * A)) ≤ ∑ l ∈ Finset.univ.erase j₀,
        F.coefficient i l * (Real.exp (P.referenceLog l u) * P.rate l u) := by
      have h1 : -(S * (ε * A)) ≤
          ∑ l ∈ Finset.univ.erase j₀, -(|F.coefficient i l| * (ε * A)) := by
        rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
        apply neg_le_neg
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun _ _ _ => abs_nonneg _)
      refine h1.trans (Finset.sum_le_sum fun l hl => ?_)
      have hl' := Finset.ne_of_mem_erase hl
      by_cases hcl : F.coefficient i l = 0
      · simp [hcl]
      · have h2 := hterm l hl' hcl
        have h4 := neg_abs_le (F.coefficient i l)
        have hprod : |F.coefficient i l| *
            (Real.exp (P.referenceLog l u) * P.rate l u) ≤
            |F.coefficient i l| * (ε * A) :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        calc -(|F.coefficient i l| * (ε * A))
            ≤ -(|F.coefficient i l| *
                (Real.exp (P.referenceLog l u) * P.rate l u)) := neg_le_neg hprod
          _ = -|F.coefficient i l| *
              (Real.exp (P.referenceLog l u) * P.rate l u) := by ring
          _ ≤ F.coefficient i l *
              (Real.exp (P.referenceLog l u) * P.rate l u) :=
            mul_le_mul_of_nonneg_right h4
              (mul_nonneg (Real.exp_pos _).le (hpos l).2.le)
    have hb := (abs_le.mp (hM i u hus)).1
    have f1 : S * (ε * A) ≤ c * A / 2 := by
      have := mul_le_mul_of_nonneg_right hεS hA0.le
      nlinarith
    have f2 : M ≤ c * A / 4 := by
      rw [div_le_iff₀ hc] at hAge; linarith
    have hsum_eq : ∑ l, F.coefficient i l * (Real.exp (P.referenceLog l u) * P.rate l u) =
        c * A + ∑ l ∈ Finset.univ.erase j₀,
          F.coefficient i l * (Real.exp (P.referenceLog l u) * P.rate l u) := by
      rw [← hsplit]
    rw [hsum_eq]
    linarith
  calc ∑ l, |F.coefficient i l| * (Real.exp (P.referenceLog l u) * P.rate l u)
      ≤ S * A := hupper
    _ ≤ 4 * S / c * P.rate i u := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      nlinarith

theorem ec_rate_eq_of_log {P1 : FreePath F} (h : P.referenceLog = P1.referenceLog)
    (i : Fin m) (u : ℝ) : P.rate i u = P1.rate i u := by
  simp [FreePath.rate, h]

theorem ec_phase_dist {P1 : FreePath F} (G0 : AngularGeometry P) (G1 : AngularGeometry P1)
    {sign : Bool} {j l : Fin m} {u v : ℝ} :
    |ecPhase G0 sign j l u v - ecPhase G1 sign j l u v| ≤
      ‖(G0.determination sign j).logarithm l (atHeight sign u v) -
        (G1.determination sign j).logarithm l (atHeight sign u v)‖ := by
  set z0 := (G0.determination sign j).logarithm l (atHeight sign u v)
  set z1 := (G1.determination sign j).logarithm l (atHeight sign u v)
  have him := Complex.abs_im_le_norm (z0 - z1)
  rw [Complex.sub_im] at him
  have hs : |lateralSign sign| = 1 := by cases sign <;> simp [lateralSign]
  calc |ecPhase G0 sign j l u v - ecPhase G1 sign j l u v|
      = |lateralSign sign * z0.im - lateralSign sign * z1.im| := by
        simp [ecPhase, z0, z1]
    _ = |lateralSign sign * (z0.im - z1.im)| := by ring_nf
    _ = |lateralSign sign| * |z0.im - z1.im| := by
        rw [abs_mul]
    _ = |z0.im - z1.im| := by rw [hs, one_mul]
    _ ≤ ‖z0 - z1‖ := him

theorem ec_phase_deriv_le (geometry : AngularGeometry P) {sign : Bool}
    {j l : Fin m} {u v : ℝ} (hv : atHeight sign u v ∈ (geometry.room sign j).domain)
    (hjl : j ≤ l) :
    deriv (ecPhase geometry sign j l u) v ≤
      (1 + geometry.error.value u) * P.rate l u := by
  rw [(ec_hasDerivAt_phase geometry (l := l) hv).deriv]
  have hspeed := geometry.angular_speed sign j l (atHeight sign u v) hjl hv
  rw [ec_atHeight_re] at hspeed
  have hstart : (geometry.room sign l).start < u := by
    have hu : (geometry.room sign j).start < u := by simpa [ec_atHeight_re] using hv.1
    rwa [geometry.common_start] at hu ⊢
  have hpos := (geometry.rates_positive sign l u hstart).le
  have herr := geometry.error.nonnegative u
  have := (abs_le.mp hspeed).2
  nlinarith

theorem ec_height_of_phase (geometry : AngularGeometry P) {sign : Bool}
    {j : Fin m} {u a b : ℝ} (hu : (geometry.room sign j).start < u)
    (ha : (geometry.room sign j).lower u < a) (hb : b < (geometry.room sign j).upper u)
    (hab : a ≤ b) :
    ecPhase geometry sign j j u b - ecPhase geometry sign j j u a ≤
      (1 + geometry.error.value u) * P.rate j u * (b - a) := by
  set f := ecPhase geometry sign j j u
  have hroom : ∀ t ∈ Icc a b, atHeight sign u t ∈ (geometry.room sign j).domain := by
    intro t ht
    exact (ec_atHeight_mem_band_iff _ _ _).mpr ⟨hu, ha.trans_le ht.1, ht.2.trans_lt hb⟩
  have hcont : ContinuousOn f (Icc a b) := fun t ht =>
    (ec_hasDerivAt_phase geometry (l := j) (hroom t ht)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Icc a b)) := fun t ht =>
    (ec_hasDerivAt_phase geometry (l := j)
      (hroom t (interior_subset ht))).differentiableAt.differentiableWithinAt
  have hderiv : ∀ t ∈ interior (Icc a b), deriv f t ≤
      (1 + geometry.error.value u) * P.rate j u := fun t ht =>
    ec_phase_deriv_le geometry (hroom t (interior_subset ht)) le_rfl
  simpa [f, mul_assoc] using
    (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hcont hdiff hderiv a
      (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab) hab

end Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
