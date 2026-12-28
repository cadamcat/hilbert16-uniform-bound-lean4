import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearizer.Defs
import Hilbert16.BoxKernels.SimpleZero.FormProof.Remainder.Defs
import Hilbert16.BoxKernels.SimpleZero.FormProof.Remainder.Pending.LinDerivBound
import Hilbert16.BoxKernels.SimpleZero.FormProof.Remainder.Pending.LinLower
import Hilbert16.BoxKernels.SimpleZero.FormProof.Remainder.Pending.ProfileInverse
import Hilbert16.BoxKernels.SimpleZero.FormProof.Remainder.Pending.RemAnalytic
import Hilbert16.BoxKernels.SimpleZero.FormProof.Remainder.Pending.RemReal
import Hilbert16.BoxKernels.SimpleZero.FormProof.Remainder.Pending.StateInverse
/-!
# Uniform linearization step: `exists_remainder`

The remainder `g̃(ω, Y, v) = (b̄/b) D_r ψ` in the inverse coordinates of the
profile change and of the linearizer. Source: 10-terminal.tex:220–245.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.AdditivePrimitives Set Metric

/-- Step 4: the remainder. The state map `z ↦ ψ` is invertible on the tube
(`|ψ_z - 1| ≤ 1/2`), and the profile map `X ↦ X e^{r H / b̄}` is invertible
near `0` (`|H| ≤ Kh ‖X‖`); in these inverses `g̃(ω, Y, v) = (b̄/b) D_r ψ` is
bounded by `M₁` on the room `‖ω - ω₀‖ < ρ₁`, `‖Y‖, |v| < ρr`, vanishes at
`Y = 0`, and is real on real points. Source: 10-terminal.tex:220–245. -/
theorem exists_remainder (D : ℕ) (Q : Finset ℚ) (m ρa ρb Kb Kh ρc C Lr : ℝ)
    (hm : 0 < m) (hρa : 0 < ρa) (hρb : 0 < ρb) (hρba : ρb ≤ ρa)
    (hKb : 0 < Kb) (hKh : 0 < Kh) (hρc : 0 < ρc) (hC : 1 ≤ C) (hLr : 0 < Lr) :
    ∃ ρ₁ ρr M₁ Cp : ℝ, 0 < ρ₁ ∧ ρ₁ ≤ ρb ∧ 0 < ρr ∧ 0 < M₁ ∧ 1 ≤ Cp ∧
      ∀ (k r : ℕ), k + r + 1 ≤ D → ∀ (rt : Fin r → ℚ), (∀ j, rt j ≠ 0 ∧ rt j ∈ Q) →
      ∀ (ω₀ : Space k) (ζ₀ : ℝ) (root b bbar pot lin : ComplexSpace (k + r + 1) → ℂ),
        (∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → root w = root w') →
        AnalyticOnNhd ℂ root (baseBoxC (complexify ω₀) ρa) →
        (∀ w ∈ baseBoxC (complexify ω₀) ρa,
          ‖root w - ζ₀‖ ≤ Lr * max ‖argOrdC w - complexify ω₀‖ ‖argProfC w‖) →
        AnalyticOnNhd ℂ b (baseBoxC (complexify ω₀) ρa) →
        (∀ w ∈ baseBoxC (complexify ω₀) ρa, m / 2 ≤ ‖b w‖ ∧ ‖b w‖ ≤ Kb) →
        (∀ x : Space (k + r + 1), complexify x ∈ baseBoxC (complexify ω₀) ρa →
          (b (complexify x)).im = 0) →
        (∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → bbar w = bbar w') →
        (∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → pot w = pot w') →
        AnalyticOnNhd ℂ bbar (baseBoxC (complexify ω₀) ρb) →
        AnalyticOnNhd ℂ pot (baseBoxC (complexify ω₀) ρb) →
        (∀ w ∈ baseBoxC (complexify ω₀) ρb, m / 4 ≤ ‖bbar w‖ ∧ ‖bbar w‖ ≤ Kb) →
        (∀ w ∈ baseBoxC (complexify ω₀) ρb, ‖pot w‖ ≤ Kh * ‖argProfC w‖) →
        (∀ x : Space (k + r + 1), complexify x ∈ baseBoxC (complexify ω₀) ρb →
          (bbar (complexify x)).im = 0 ∧ (pot (complexify x)).im = 0) →
        AnalyticOnNhd ℂ lin {w | w ∈ baseBoxC (complexify ω₀) ρa ∧
          ‖w (Fin.last _) - root w‖ < ρc} →
        (∀ w, w ∈ baseBoxC (complexify ω₀) ρa → ‖w (Fin.last _) - root w‖ < ρc →
          ‖stateDeriv lin w - 1‖ ≤ 1 / 2 ∧ ‖lin w‖ ≤ C * ‖w (Fin.last _) - root w‖) →
        (∀ w ∈ baseBoxC (complexify ω₀) ρa, lin (setStateC w (root w)) = 0) →
        (∀ x : Space (k + r + 1), complexify x ∈ baseBoxC (complexify ω₀) ρa →
          ‖complexify x (Fin.last _) - root (complexify x)‖ < ρc →
          (lin (complexify x)).im = 0) →
        ∃ rem : BoundedAnalyticField (k + r + 1), rem.bound = M₁ ∧
          polyC (complexify ω₀) 0 ρ₁ ∩ {w | ‖argProfC w‖ < ρr ∧ ‖w (Fin.last _)‖ < ρr} ⊆
            rem.domain ∧
          (∀ w ∈ rem.domain, argProfC w = 0 → rem.value w = 0) ∧
          (∀ w ∈ baseBoxC (complexify ω₀) ρ₁, ‖profChange rt pot bbar w‖ ≤ Cp * ‖argProfC w‖) ∧
          (∀ w, w ∈ baseBoxC (complexify ω₀) ρ₁ → ‖w (Fin.last _) - root w‖ < ρc →
            ‖profChange rt pot bbar w‖ < ρr → ‖lin w‖ < ρr →
            rem.value (mkArgC (argOrdC w) (profChange rt pot bbar w) (lin w)) * b w =
              bbar w * rateEuler rt lin w) := by
  obtain ⟨δp, Cp, hδp, hδpb, hCp, hCpδ, hprof⟩ := exists_profile_inverse Q m ρb Kh hm hρb hKh
  obtain ⟨δs, hδs, hδsa, hstate⟩ := exists_state_inverse ρa ρc C Lr hρa hρc hC hLr
  set δd : ℝ := min (ρa / 2) (min (ρc / 8) (ρc / (32 * Lr))) with hδddef
  have hδd : 0 < δd := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδda : 2 * δd ≤ ρa := by have := min_le_left (ρa / 2) (min (ρc / 8) (ρc / (32 * Lr))); linarith
  have hδdc : δd ≤ ρc / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hδdL : 4 * Lr * δd ≤ ρc / 8 := by
    have h := (min_le_right (ρa / 2) (min (ρc / 8) (ρc / (32 * Lr)))).trans (min_le_right _ _)
    rw [← hδddef, le_div_iff₀ (by positivity)] at h
    linarith
  set ρ₁ : ℝ := min δp (min δs δd) with hρ₁def
  have hρ₁ : 0 < ρ₁ := lt_min hδp (lt_min hδs hδd)
  have hρ₁p : ρ₁ ≤ δp := min_le_left _ _
  have hρ₁s : ρ₁ ≤ δs := (min_le_right _ _).trans (min_le_left _ _)
  have hρ₁d : ρ₁ ≤ δd := (min_le_right _ _).trans (min_le_right _ _)
  have hρ₁b : ρ₁ ≤ ρb := hρ₁p.trans hδpb
  have hρ₁a : ρ₁ ≤ ρa := hρ₁b.trans hρba
  set ρr : ℝ := ρ₁ / Cp with hρrdef
  have hCp0 : 0 < Cp := by linarith
  have hρr : 0 < ρr := div_pos hρ₁ hCp0
  have hρr₁ : ρr ≤ ρ₁ := div_le_self hρ₁.le hCp
  have hCpρr : Cp * ρr = ρ₁ := by rw [hρrdef]; field_simp
  set Qm : ℝ := 1 + ∑ q ∈ Q, |(q : ℝ)| with hQmdef
  have hQm : 0 < Qm := by positivity
  set M₁ : ℝ := (2 * Kb / m) * ((D : ℝ) * Qm * ρ₁ * (2 * C * ρc / δd)) + 1 with hM₁def
  have hM₁ : 0 < M₁ := by positivity
  refine ⟨ρ₁, ρr, M₁, Cp, hρ₁, hρ₁b, hρr, hM₁, hCp, ?_⟩
  intro k r hk rt hrt ω₀ ζ₀ root b bbar pot lin hread han hnear hban hbb hbreal hbbr hpr hbban
    hpan hbbb hpsz hbpreal hlan hlprop hlzero hlreal
  set B := fun s : ℝ => baseBoxC (r := r) (complexify ω₀) s with hBdef
  have hBmono : ∀ {s t : ℝ}, s ≤ t → B s ⊆ B t :=
    fun hst w hw => ⟨hw.1.trans_le hst, hw.2.trans_le hst⟩
  -- the tube is open
  set T : Set (ComplexSpace (k + r + 1)) :=
    {w | w ∈ baseBoxC (complexify ω₀) ρa ∧ ‖w (Fin.last _) - root w‖ < ρc} with hTdef
  have hTo : IsOpen T := by
    have hBo : IsOpen (baseBoxC (r := r) (complexify ω₀) ρa) := by
      have h1 : Continuous (argOrdC : ComplexSpace (k + r + 1) → ComplexSpace k) :=
        continuous_pi fun i => continuous_apply _
      have h2 : Continuous (argProfC : ComplexSpace (k + r + 1) → ComplexSpace r) :=
        continuous_pi fun j => continuous_apply _
      exact (isOpen_lt (continuous_norm.comp (h1.sub continuous_const)) continuous_const).inter
        (isOpen_lt (continuous_norm.comp h2) continuous_const)
    have hc : ContinuousOn (fun w : ComplexSpace (k + r + 1) => ‖w (Fin.last _) - root w‖)
        (baseBoxC (complexify ω₀) ρa) :=
      ((continuous_apply _).continuousOn.sub han.continuousOn).norm
    exact hc.isOpen_inter_preimage hBo isOpen_Iio
  -- the lower bound of the linearizer
  have hlow := lin_state_lower hread hlan (fun w hw hz => (hlprop w hw hz).1) hlzero
  obtain ⟨Ξ, hΞr, hΞan, hΞb, hΞright, hΞleft, hΞsize, hΞreal⟩ :=
    hprof k r rt hrt ω₀ bbar pot hbbr hpr hbban hpan (fun w hw => (hbbb w hw).1) hpsz hbpreal
  obtain ⟨Z, hZan, hZprop, hZuniq, hZreal⟩ := hstate k r ω₀ ζ₀ root lin hread hnear hlan
    (fun w hw hz => ⟨(hlprop w hw hz).1, (hlprop w hw hz).2, hlow w hw hz⟩) hlzero hlreal
  set Ω := remDomain (r := r) (complexify ω₀) ρ₁ ρr with hΩdef
  -- facts about the remainder points
  have hW_ord : ∀ y, argOrdC (remPoint Ξ Z y) = argOrdC y := by
    intro y; unfold remPoint remBase; rw [argOrdC_setStateC, ordC_mkArgC]
  have hW_prof : ∀ y, argProfC (remPoint Ξ Z y) = Ξ y := by
    intro y; unfold remPoint remBase; rw [argProfC_setStateC, profC_mkArgC]
  have hW_last : ∀ y, remPoint Ξ Z y (Fin.last _) = Z (remBase Ξ y) := by
    intro y; unfold remPoint; rw [setStateC_last]
  have hW_root : ∀ y, root (remPoint Ξ Z y) = root (remBase Ξ y) := by
    intro y; unfold remPoint
    exact hread _ _ (argOrdC_setStateC _ _) (argProfC_setStateC _ _)
  have hyB : ∀ y ∈ Ω, y ∈ B δp := fun y hy =>
    ⟨hy.1.trans_le hρ₁p, hy.2.1.trans_le (hρr₁.trans hρ₁p)⟩
  have hΞlt : ∀ y ∈ Ω, ‖Ξ y‖ < ρ₁ := by
    intro y hy
    calc ‖Ξ y‖ ≤ Cp * ‖argProfC y‖ := hΞb y (hyB y hy)
      _ < Cp * ρr := mul_lt_mul_of_pos_left hy.2.1 hCp0
      _ = ρ₁ := hCpρr
  have hbaseP : ∀ y ∈ Ω, remBase Ξ y ∈ polyC (complexify ω₀) 0 δs := by
    intro y hy
    refine ⟨?_, ?_, ?_⟩
    · unfold remBase; rw [ordC_mkArgC]; exact hy.1.trans_le hρ₁s
    · unfold remBase; rw [profC_mkArgC]; exact (hΞlt y hy).trans_le hρ₁s
    · unfold remBase; rw [lastC_mkArgC, sub_zero]
      exact hy.2.2.trans_le (hρr₁.trans hρ₁s)
  have hWB : ∀ y ∈ Ω, remPoint Ξ Z y ∈ B ρ₁ := by
    intro y hy
    refine ⟨?_, ?_⟩
    · rw [hW_ord]; exact hy.1
    · rw [hW_prof]; exact hΞlt y hy
  have hWs : ∀ y ∈ Ω, ‖remPoint Ξ Z y (Fin.last _) - root (remPoint Ξ Z y)‖ < ρc / 2 := by
    intro y hy
    rw [hW_last, hW_root]
    exact (hZprop _ (hbaseP y hy)).1
  have hWT : ∀ y ∈ Ω, remPoint Ξ Z y ∈ T := fun y hy =>
    ⟨hBmono hρ₁a (hWB y hy), (hWs y hy).trans (by linarith)⟩
  -- the bound
  have hbound : ∀ y ∈ Ω, ‖remValue rt b bbar lin Ξ Z y‖ ≤ M₁ := by
    intro y hy
    set W := remPoint Ξ Z y with hWdef
    have hWa : W ∈ B ρa := hBmono hρ₁a (hWB y hy)
    have hWb : W ∈ B ρb := hBmono hρ₁b (hWB y hy)
    have hq : ‖bbar W / b W‖ ≤ 2 * Kb / m := by
      rw [norm_div]
      have h1 := (hbbb W hWb).2
      have h2 := (hbb W hWa).1
      rw [div_le_div_iff₀ (by linarith) hm]
      nlinarith [norm_nonneg (bbar W)]
    have hWd : W ∈ baseBoxC (complexify ω₀) δd := hBmono hρ₁d (hWB y hy)
    have hcd : ∀ i, ‖coordDeriv i lin W‖ ≤ 2 * C * ρc / δd := fun i =>
      lin_coordDeriv_bound hnear hlan (fun w hw hz => (hlprop w hw hz).2) hLr.le
        (by linarith) hδd hδda hδdc hδdL hWd (hWs y hy) i
    have hR : ‖rateEuler rt lin W‖ ≤ (D : ℝ) * Qm * ρ₁ * (2 * C * ρc / δd) := by
      unfold rateEuler
      have hterm : ∀ j : Fin r, ‖(rt j : ℂ) * argProfC W j *
          coordDeriv (Fin.castAdd 1 (Fin.natAdd k j)) lin W‖ ≤ Qm * ρ₁ * (2 * C * ρc / δd) := by
        intro j
        rw [norm_mul, norm_mul]
        have hr1 : ‖(rt j : ℂ)‖ ≤ Qm := by
          rw [show ((rt j : ℚ) : ℂ) = (((rt j : ℚ) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
            Real.norm_eq_abs]
          have := Finset.single_le_sum (f := fun q : ℚ => |(q : ℝ)|) (fun q _ => abs_nonneg _)
            (hrt j).2
          linarith
        have hr2 : ‖argProfC W j‖ ≤ ρ₁ := by
          refine (norm_le_pi_norm (argProfC W) j).trans ?_
          rw [hW_prof]; exact (hΞlt y hy).le
        have hr3 := hcd (Fin.castAdd 1 (Fin.natAdd k j))
        have h0 : 0 ≤ 2 * C * ρc / δd := by positivity
        exact mul_le_mul (mul_le_mul hr1 hr2 (norm_nonneg _) hQm.le) hr3 (norm_nonneg _)
          (by positivity)
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hrD : (r : ℝ) ≤ D := by exact_mod_cast (by omega : r ≤ D)
      have h0 : 0 ≤ Qm * ρ₁ * (2 * C * ρc / δd) := by positivity
      nlinarith
    unfold remValue
    rw [← hWdef, norm_mul]
    have h0 : 0 ≤ (D : ℝ) * Qm * ρ₁ * (2 * C * ρc / δd) := by positivity
    calc ‖bbar W / b W‖ * ‖rateEuler rt lin W‖
        ≤ (2 * Kb / m) * ((D : ℝ) * Qm * ρ₁ * (2 * C * ρc / δd)) :=
          mul_le_mul hq hR (norm_nonneg _) (by positivity)
      _ ≤ M₁ := by rw [hM₁def]; linarith
  refine ⟨{
    domain := Ω
    domain_open := remDomain_isOpen _ _ _
    value := remValue rt b bbar lin Ξ Z
    analytic := fun y hy => by
      have hWa : remPoint Ξ Z y ∈ B ρa := hBmono hρ₁a (hWB y hy)
      have hWb : remPoint Ξ Z y ∈ B ρb := hBmono hρ₁b (hWB y hy)
      have hbne : b (remPoint Ξ Z y) ≠ 0 := by
        intro h0; have := (hbb _ hWa).1; rw [h0, norm_zero] at this; linarith
      exact remValue_analyticAt rt (hΞan y (hyB y hy)) (hZan _ (hbaseP y hy)) (hban _ hWa) hbne
        (hbban _ hWb) (hlan _ (hWT y hy))
    bound := M₁
    bound_positive := hM₁
    bounded := hbound
    real_values := fun x hx => by
      have hx' : complexify x ∈ Ω := hx
      exact remValue_real rt (hΞreal x (hyB _ hx')) (hbaseP _ hx')
        (fun x' hx'' => hZreal x' hx'') (hBmono hρ₁a (hWB _ hx')) hbreal
        (hBmono hρ₁b (hWB _ hx')) (fun x' hx'' => (hbpreal x' hx'').1) hTo (hWT _ hx') hlan
        (fun x' hx'' => hlreal x' hx''.1 hx''.2) }, rfl, ?_, ?_, ?_, ?_⟩
  · -- room
    intro w hw
    exact ⟨hw.1.1, hw.2.1, hw.2.2⟩
  · -- vanishing at zero profiles
    intro y hy h0
    have hΞ0 : Ξ y = 0 := by
      have := hΞb y (hyB y hy)
      rw [h0, norm_zero, mul_zero] at this
      exact norm_le_zero_iff.mp this
    show remValue rt b bbar lin Ξ Z y = 0
    unfold remValue rateEuler
    rw [Finset.sum_eq_zero, mul_zero]
    intro j _
    rw [hW_prof, hΞ0]
    simp
  · -- profile size
    intro w hw
    exact hΞsize w (hBmono hρ₁p hw)
  · -- the remainder identity
    intro w hw hz hY hv
    set y := mkArgC (argOrdC w) (profChange rt pot bbar w) (lin w) with hy
    have hΞy : Ξ y = argProfC w := by
      rw [hΞr y (mkArgC (argOrdC w) (profChange rt pot bbar w) 0)
        (by rw [hy, ordC_mkArgC, ordC_mkArgC]) (by rw [hy, profC_mkArgC, profC_mkArgC])]
      exact hΞleft w (hBmono hρ₁p hw) (hY.trans_le (hρr₁.trans hρ₁p))
    have hbase : remBase Ξ y = setStateC w (lin w) := by
      unfold remBase; rw [hΞy, hy, ordC_mkArgC, lastC_mkArgC, mkArgC_blocks]
    have hZw : Z (remBase Ξ y) = w (Fin.last _) := by
      rw [hbase]; exact hZuniq w (hBmono hρ₁s hw) hz (hv.trans_le (hρr₁.trans hρ₁s))
    have hpt : remPoint Ξ Z y = w := by
      unfold remPoint
      rw [hZw, hbase, setStateC_setStateC]
      unfold setStateC; exact Function.update_eq_self _ _
    have hbne : b w ≠ 0 := by
      intro h0; have := (hbb w (hBmono hρ₁a hw)).1; rw [h0, norm_zero] at this; linarith
    show remValue rt b bbar lin Ξ Z y * b w = bbar w * rateEuler rt lin w
    unfold remValue
    rw [hpt]
    field_simp

end Hilbert16.BoxKernels
