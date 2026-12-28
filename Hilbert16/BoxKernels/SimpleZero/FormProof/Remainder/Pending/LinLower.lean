import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearizer.Defs
/-!
# The linearizer is comparable to the state distance
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.AdditivePrimitives Set Metric

/-
Proof sketch:
Fix `w` in the tube, `c = root w`, `u = w last - c`. For `t ∈ [0,1]` the point `setStateC w (c + t u)` is
in the tube (`root` reads `(ω, X)`, `‖t u‖ ≤ ‖u‖`), so `φ(t) = lin (setStateC w (c + t u))` has
derivative `u · stateDeriv lin (setStateC w (c + t u))` (chain rule along the state line;
`stateDeriv` at a point of the line is the derivative of `ζ ↦ lin (setStateC w ζ)`). FTC:
`lin w - 0 = u ∫₀¹ stateDeriv lin (…) dt`, and `‖∫₀¹ stateDeriv lin (…) dt - 1‖ ≤ 1/2`, so
`‖lin w‖ ≥ ‖u‖ / 2`.
-/
/-- On the tube where `|ψ_z - 1| ≤ 1/2` and `ψ(c) = 0`, `|z - c| ≤ 2 |ψ|`. -/
theorem lin_state_lower {k r : ℕ} {ω₀ : ComplexSpace k} {ρa ρc : ℝ}
    {root lin : ComplexSpace (k + r + 1) → ℂ}
    (hread : ∀ w w', argOrdC w = argOrdC w' → argProfC w = argProfC w' → root w = root w')
    (han : AnalyticOnNhd ℂ lin {w | w ∈ baseBoxC ω₀ ρa ∧ ‖w (Fin.last _) - root w‖ < ρc})
    (hder : ∀ w, w ∈ baseBoxC ω₀ ρa → ‖w (Fin.last _) - root w‖ < ρc →
      ‖stateDeriv lin w - 1‖ ≤ 1 / 2)
    (hzero : ∀ w ∈ baseBoxC ω₀ ρa, lin (setStateC w (root w)) = 0) :
    ∀ w, w ∈ baseBoxC ω₀ ρa → ‖w (Fin.last _) - root w‖ < ρc →
      ‖w (Fin.last _) - root w‖ ≤ 2 * ‖lin w‖ := by
  intro w hw hdist
  set c : ℂ := root w
  set u : ℂ := w (Fin.last _) - c
  set f : ℂ → ℂ := fun ζ => lin (setStateC w ζ)
  let φ : ℝ → ℂ := fun t => f (c + (t : ℂ) * u)
  let ψ : ℝ → ℂ := fun t => stateDeriv lin (setStateC w (c + (t : ℂ) * u))
  have hfan : AnalyticOnNhd ℂ f (ball c ρc) := by
    intro ζ hζ
    rw [mem_ball, dist_eq_norm] at hζ
    have hroot : root (setStateC w ζ) = c :=
      hread _ _ (argOrdC_setStateC w ζ) (argProfC_setStateC w ζ)
    have hmem : setStateC w ζ ∈
        {x | x ∈ baseBoxC ω₀ ρa ∧ ‖x (Fin.last _) - root x‖ < ρc} := by
      refine ⟨mem_baseBoxC_setStateC ζ hw, ?_⟩
      rw [setStateC_last, hroot]
      exact hζ
    have hmap : AnalyticAt ℂ (fun ξ : ℂ => setStateC w ξ) ζ := by
      rw [analyticAt_pi_iff]
      intro i
      by_cases hi : i = Fin.last _
      · subst hi
        simp only [setStateC, Function.update_self]
        exact analyticAt_id
      · rw [show (fun ξ : ℂ => setStateC w ξ i) = fun _ => w i by
          funext ξ
          unfold setStateC
          exact Function.update_of_ne hi ξ w]
        exact analyticAt_const
    exact (han _ hmem).comp hmap
  have hseg (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
      ‖(t : ℂ) * u‖ < ρc := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
    calc
      t * ‖u‖ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
      _ = ‖u‖ := one_mul _
      _ < ρc := hdist
  have hball (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      c + (t : ℂ) * u ∈ ball c ρc := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hseg t ht.1 ht.2
  have hψeq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ψ t = deriv f (c + (t : ℂ) * u) := by
    rw [show ψ t = stateDeriv lin (setStateC w (c + (t : ℂ) * u)) from rfl,
      stateDeriv_setStateC_add]
    exact deriv_comp_const_add (f := f) c ((t : ℂ) * u)
  have hderOn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖ψ t - 1‖ ≤ 1 / 2 := by
    have hroot : root (setStateC w (c + (t : ℂ) * u)) = c :=
      hread _ _ (argOrdC_setStateC _ _) (argProfC_setStateC _ _)
    have hbase : setStateC w (c + (t : ℂ) * u) ∈ baseBoxC ω₀ ρa :=
      mem_baseBoxC_setStateC _ hw
    have hlt : ‖(setStateC w (c + (t : ℂ) * u)) (Fin.last _) -
        root (setStateC w (c + (t : ℂ) * u))‖ < ρc := by
      rw [setStateC_last, hroot, add_sub_cancel_left]
      exact hseg t ht.1 ht.2
    exact hder _ hbase hlt
  have hpath (t : ℝ) : HasDerivAt (fun s : ℝ => c + (s : ℂ) * u) u t := by
    have hid : HasDerivAt (fun s : ℝ => s) (1 : ℝ) t := hasDerivAt_id' t
    have hsmul : HasDerivAt (fun s : ℝ => s • u) ((1 : ℝ) • u) t := hid.smul_const u
    simpa using hsmul.const_add c
  have hφderiv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt φ (ψ t * u) t := by
    have hfAt : HasDerivAt f (deriv f (c + (t : ℂ) * u)) (c + (t : ℂ) * u) :=
      ((hfan _ (hball t ht)).differentiableAt).hasDerivAt
    rw [hψeq t ht]
    unfold φ
    exact hfAt.comp t (hpath t)
  have hcontψ : ContinuousOn ψ (Icc (0 : ℝ) 1) := by
    have hpathCont : ContinuousOn (fun t : ℝ => c + (t : ℂ) * u) (Icc (0 : ℝ) 1) :=
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
    have hmaps : MapsTo (fun t : ℝ => c + (t : ℂ) * u) (Icc (0 : ℝ) 1) (ball c ρc) :=
      fun t ht => hball t ht
    have hcomp : ContinuousOn (fun t : ℝ => deriv f (c + (t : ℂ) * u)) (Icc (0 : ℝ) 1) :=
      (hfan.deriv).continuousOn.comp' hpathCont hmaps
    exact hcomp.congr fun t ht => hψeq t ht
  have hintψ : IntervalIntegrable ψ MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hcontψ
  have hintφ' : IntervalIntegrable (fun t : ℝ => ψ t * u) MeasureTheory.volume 0 1 :=
    (hcontψ.mul_const u).intervalIntegrable_of_Icc (zero_le_one : (0 : ℝ) ≤ 1)
  have hderivIcc : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt φ (ψ t * u) t := by
    intro t ht
    rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
    exact hφderiv t ht
  have hFTC : (∫ t in (0 : ℝ)..1, ψ t * u) = φ 1 - φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderivIcc hintφ'
  have hφ0 : φ 0 = 0 := by
    have : φ 0 = f c := by simp [φ, f]
    rw [this]
    simpa [f, c] using hzero w hw
  have hφ1 : φ 1 = lin w := by
    have hcu : c + u = w (Fin.last _) := by
      rw [show u = w (Fin.last _) - c from rfl, add_comm, sub_add_cancel]
    have hw' : setStateC w (w (Fin.last _)) = w := by
      unfold setStateC
      exact Function.update_eq_self _ _
    have : φ 1 = f (c + u) := by simp [φ]
    rw [this, hcu]
    simp [f, hw']
  have hlin : lin w = (∫ t in (0 : ℝ)..1, ψ t) * u := by
    rw [← hφ1, ← sub_zero (φ 1), ← hφ0, ← hFTC, intervalIntegral.integral_mul_const]
  have hint1 : IntervalIntegrable (fun _ : ℝ => (1 : ℂ)) MeasureTheory.volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have hsubI : (∫ t in (0 : ℝ)..1, ψ t - 1) = (∫ t in (0 : ℝ)..1, ψ t) - 1 := by
    rw [intervalIntegral.integral_sub hintψ hint1, intervalIntegral.integral_const]
    simp
  have hdiff : ‖(∫ t in (0 : ℝ)..1, ψ t) - 1‖ ≤ 1 / 2 := by
    rw [← hsubI]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (C := (1 : ℝ) / 2)
      (f := fun t : ℝ => ψ t - 1) ?_
    · simpa using hle
    intro t ht
    rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
    exact hderOn t ⟨ht.1.le, ht.2⟩
  have hhalf : 1 / 2 ≤ ‖∫ t in (0 : ℝ)..1, ψ t‖ := by
    have htri := norm_add_le ((1 : ℂ) - ∫ t in (0 : ℝ)..1, ψ t) (∫ t in (0 : ℝ)..1, ψ t)
    have hrev : ‖(1 : ℂ) - ∫ t in (0 : ℝ)..1, ψ t‖ =
        ‖(∫ t in (0 : ℝ)..1, ψ t) - 1‖ := by
      rw [← norm_neg, neg_sub]
    rw [sub_add_cancel, norm_one, hrev] at htri
    linarith
  have hlow : ‖u‖ * (1 / 2) ≤ ‖lin w‖ := by
    rw [hlin, norm_mul, mul_comm ‖u‖ (1 / 2)]
    exact mul_le_mul_of_nonneg_right hhalf (norm_nonneg u)
  calc
    ‖u‖ = 2 * (‖u‖ * (1 / 2)) := by ring
    _ ≤ 2 * ‖lin w‖ := mul_le_mul_of_nonneg_left hlow (by norm_num : (0 : ℝ) ≤ 2)

end Hilbert16.BoxKernels
