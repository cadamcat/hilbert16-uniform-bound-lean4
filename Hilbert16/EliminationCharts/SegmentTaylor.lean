import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.Taylor
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
/-!
# Taylor estimates on retained transverse segments

Ambient coordinate derivatives are taken before restricting to a line.
All estimates use the actual segment and its actual finite derivative bound.
-/

noncomputable section

namespace Hilbert16.EliminationCharts

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {D : ℕ} {f : Space D → ℝ} {x : Space D}

/-- Every finite ambient derivative word remains analytic near an analytic
input. Source: `05-elimination.tex:270–282,307–312`. -/
theorem analyticAt_ambientJet (hf : AnalyticAt ℝ f x) (word : List (Fin D)) :
    AnalyticAt ℝ (ambientJet word f) x := by
  induction word with
  | nil => exact hf
  | cons i word ih =>
    exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).analyticAt _).comp ih.fderiv

/-- Repeated derivatives in one ambient coordinate are the actual
multilinear derivatives applied to that repeated coordinate vector.
Source: `05-elimination.tex:270–282`. -/
theorem ambientJet_replicate (hf : AnalyticAt ℝ f x) (slot : Fin D) (j : ℕ) :
    ambientJet (List.replicate j slot) f x =
      iteratedFDeriv ℝ j f x (fun _ => Pi.single slot 1) := by
  induction j generalizing x with
  | zero => simp [ambientJet]
  | succ j ih =>
    have hfg : ambientJet (List.replicate j slot) f =ᶠ[𝓝 x]
        fun y => iteratedFDeriv ℝ j f y (fun _ => Pi.single slot 1) := by
      filter_upwards [hf.eventually_analyticAt] with y hy
      exact ih hy
    have hj : AnalyticAt ℝ (iteratedFDeriv ℝ j f) x :=
      (show AnalyticOnNhd ℝ f {y | AnalyticAt ℝ f y} from fun _ hy => hy).iteratedFDeriv j x hf
    simp only [List.replicate_succ, ambientJet]
    rw [hfg.fderiv_eq,
      fderiv_continuousMultilinear_apply_const_apply hj.differentiableAt]
    rfl

/-- A coordinate word consisting of one repeated slot has norm at most the
full derivative norm at the same point. -/
theorem norm_ambientJet_replicate_le (hf : AnalyticAt ℝ f x) (slot : Fin D) (j : ℕ) :
    ‖ambientJet (List.replicate j slot) f x‖ ≤ ‖iteratedFDeriv ℝ j f x‖ := by
  rw [ambientJet_replicate hf slot j]
  apply ContinuousMultilinearMap.unit_le_opNorm
  apply pi_norm_le_iff_of_nonneg zero_le_one |>.2
  intro i
  apply pi_norm_le_iff_of_nonneg zero_le_one |>.2
  intro k
  by_cases hk : k = slot <;> simp [hk]

/-- The line varies only the named independent slot. -/
def coordinateLine (slot : Fin D) (x : Space D) (v : ℝ) (t : ℝ) : Space D :=
  x + t • (v • Pi.single slot 1)

/-- Line differentiation retains the ambient coordinate derivative and
the exact scalar velocity factor. Source: `05-elimination.tex:270–282`. -/
theorem iteratedDeriv_coordinateLine (slot : Fin D) (v t : ℝ) (j : ℕ)
    (hf : AnalyticAt ℝ f (coordinateLine slot x v t)) :
    iteratedDeriv j (fun s => f (coordinateLine slot x v s)) t =
      v ^ j * ambientJet (List.replicate j slot) f (coordinateLine slot x v t) := by
  induction j generalizing t with
  | zero => simp [ambientJet]
  | succ j ih =>
    have hline : HasDerivAt (coordinateLine slot x v) (v • Pi.single slot 1) t := by
      let velocity : Space D := v • Pi.single slot 1
      change HasDerivAt (fun s : ℝ => x + s • velocity) velocity t
      simpa only [id_eq, one_smul] using
        (((hasDerivAt_id t).smul_const velocity).const_add x)
    have hfg : iteratedDeriv j (fun s => f (coordinateLine slot x v s)) =ᶠ[𝓝 t]
        fun s => v ^ j * ambientJet (List.replicate j slot) f (coordinateLine slot x v s) := by
      have hcont : ContinuousAt (coordinateLine slot x v) t := hline.continuousAt
      filter_upwards [hcont.eventually hf.eventually_analyticAt] with s hs
      exact ih s hs
    have hdiff := (analyticAt_ambientJet hf (List.replicate j slot)).differentiableAt
    have hderiv := (hdiff.hasFDerivAt.comp_hasDerivAt t hline).const_mul (v ^ j)
    simp only [Function.comp_def] at hderiv
    rw [iteratedDeriv_succ, hfg.deriv_eq, hderiv.deriv]
    simp only [ContinuousLinearMap.map_smul, smul_eq_mul, List.replicate_succ, ambientJet, pow_succ]
    ring

/-- The line from the current input to its transverse center retains every
other independent coordinate exactly. -/
theorem coordinateLine_to_center (slot : Fin D) (x : Space D) :
    coordinateLine slot x (-x slot) 1 = transverseCenter slot x := by
  ext i
  by_cases hi : i = slot
  · subst hi
    simp [coordinateLine, transverseCenter, smul_eq_mul]
  · simp [coordinateLine, transverseCenter, smul_eq_mul, hi]

/-- The explicit reverse Taylor formula has a remainder controlled only by
the actual finite derivative bound on the retained segment. No ordinary
neighborhood of fixed radius is assumed.
Source: `05-elimination.tex:270–282,454–470`. -/
theorem reverseTaylor_error_on_segment (slot : Fin D) (J : ℕ) (hJ : 0 < J) (C : ℝ)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1,
      AnalyticAt ℝ f (coordinateLine slot x (-x slot) t))
    (hC : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ J f (coordinateLine slot x (-x slot) t)‖ ≤ C) :
    |reverseTaylor slot J f x - f (transverseCenter slot x)| ≤
      C * |x slot| ^ J / (Nat.factorial (J - 1) : ℝ) := by
  obtain ⟨n, rfl⟩ : ∃ n, J = n + 1 := ⟨J - 1, by omega⟩
  let g : ℝ → ℝ := fun t => f (coordinateLine slot x (-x slot) t)
  have hg : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℝ g t := by
    intro t ht
    exact (hf t ht).comp (show AnalyticAt ℝ (coordinateLine slot x (-x slot)) t by
      unfold coordinateLine
      fun_prop)
  have hwithin (j : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      iteratedDerivWithin j g (Icc (0 : ℝ) 1) t =
        (-x slot) ^ j * ambientJet (List.replicate j slot) f
          (coordinateLine slot x (-x slot) t) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
      (hg t ht).contDiffAt ht]
    exact iteratedDeriv_coordinateLine slot (-x slot) t j (hf t ht)
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (n + 1) g (Icc (0 : ℝ) 1) t‖ ≤ C * |x slot| ^ (n + 1) := by
    intro t ht
    rw [hwithin _ _ ht, norm_mul, Real.norm_eq_abs, abs_pow, abs_neg]
    calc
      _ ≤ |x slot| ^ (n + 1) *
          ‖iteratedFDeriv ℝ (n + 1) f (coordinateLine slot x (-x slot) t)‖ :=
        mul_le_mul_of_nonneg_left (norm_ambientJet_replicate_le (hf t ht) slot (n + 1))
          (by positivity)
      _ ≤ |x slot| ^ (n + 1) * C := by gcongr; exact hC t ht
      _ = C * |x slot| ^ (n + 1) := mul_comm _ _
  have hpoly : taylorWithinEval g n (Icc (0 : ℝ) 1) 0 1 =
      reverseTaylor slot (n + 1) f x := by
    rw [taylor_within_apply, reverseTaylor]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hwithin j 0 (by simp)]
    simp only [sub_zero, one_pow, mul_one, smul_eq_mul, coordinateLine, zero_smul, add_zero]
    ring
  have h := taylor_mean_remainder_bound (by norm_num : (0 : ℝ) ≤ 1)
    (fun t ht => (hg t ht).contDiffAt.contDiffWithinAt) (by simp : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
    hbound
  rw [hpoly] at h
  simpa [g, coordinateLine_to_center, Real.norm_eq_abs, abs_sub_comm] using h

#print axioms analyticAt_ambientJet
#print axioms ambientJet_replicate
#print axioms norm_ambientJet_replicate_le
#print axioms iteratedDeriv_coordinateLine
#print axioms coordinateLine_to_center
#print axioms reverseTaylor_error_on_segment

end Hilbert16.EliminationCharts
