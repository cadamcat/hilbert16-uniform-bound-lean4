import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.EliminationCharts.TaylorDerivatives
import Hilbert16.EliminationCharts.TaylorErrors
/-!
# Coordinate words of the reverse Taylor error

The derivative recurrence holds on a neighborhood before further ambient
derivatives are applied. Iteration loses at most one Taylor degree per
coordinate derivative and at most a factor two per step.
-/

noncomputable section

namespace Hilbert16.EliminationCharts

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {D : ℕ} {f g : Space D → ℝ} {x : Space D}

/-- Local equality is retained by every actual coordinate derivative word. -/
theorem eventuallyEq_ambientJet (h : f =ᶠ[𝓝 x] g) (word : List (Fin D)) :
    ambientJet word f =ᶠ[𝓝 x] ambientJet word g := by
  induction word with
  | nil => exact h
  | cons i word ih =>
    filter_upwards [ih.fderiv (𝕜 := ℝ)] with y hy
    exact congrArg (fun v : Space D →L[ℝ] ℝ => v (Pi.single i 1)) hy

/-- Every ambient word is linear on actual analytic local functions. -/
theorem ambientJet_sub_const_mul (word : List (Fin D)) (c : ℝ)
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    ambientJet word (fun y => f y - c * g y) x =
      ambientJet word f x - c * ambientJet word g x := by
  induction word generalizing x with
  | nil => rfl
  | cons i word ih =>
    have heq : ambientJet word (fun y => f y - c * g y) =ᶠ[𝓝 x]
        fun y => ambientJet word f y - c * ambientJet word g y := by
      filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with y hyf hyg
      exact ih hyf hyg
    have hdf := (analyticAt_ambientJet hf word).differentiableAt
    have hdg := (analyticAt_ambientJet hg word).differentiableAt
    change fderiv ℝ (ambientJet word (fun y => f y - c * g y)) x (Pi.single i 1) = _
    rw [heq.fderiv_eq, fderiv_fun_sub hdf (hdg.const_mul c), fderiv_const_mul hdg c]
    simp only [sub_apply, smul_apply, smul_eq_mul, ambientJet]

/-- The first-error recurrence remains an actual identity after any further
coordinate word. The leading coordinate is commuted through the word
before the neighborhood identity is differentiated.
Source: `05-elimination.tex:270–282,307–314`. -/
theorem ambientJet_word_reverseTaylorError (slot i : Fin D) (word : List (Fin D)) (n : ℕ)
    (hf : AnalyticAt ℝ f x) (hc : AnalyticAt ℝ f (transverseCenter slot x)) :
    ambientJet (i :: word) (reverseTaylorError slot (n + 1) f) x =
      ambientJet word (reverseTaylorError slot (n + 1) (ambientJet [i] f)) x -
        (if i = slot then (1 : ℝ) else 0) *
          ambientJet word (reverseTaylorError slot n (ambientJet [slot] f)) x := by
  have hcnear : ∀ᶠ y in 𝓝 x, AnalyticAt ℝ f (transverseCenter slot y) := by
    have hcont : ContinuousAt (transverseCenter slot : Space D → Space D) x := by
      have heq : (transverseCenter slot : Space D → Space D) = transverseCenterCLM slot := by
        funext y
        exact (transverseCenterCLM_apply slot y).symm
      rw [heq]
      exact (transverseCenterCLM slot).continuous.continuousAt
    exact hcont.eventually hc.eventually_analyticAt
  have heq : ambientJet [i] (reverseTaylorError slot (n + 1) f) =ᶠ[𝓝 x]
      fun y => reverseTaylorError slot (n + 1) (ambientJet [i] f) y -
        (if i = slot then (1 : ℝ) else 0) *
          reverseTaylorError slot n (ambientJet [slot] f) y := by
    filter_upwards [hf.eventually_analyticAt, hcnear] with y hyf hyc
    exact ambientJet_reverseTaylorError slot i n hyf hyc
  have hperm : ([i] ++ word).Perm (word ++ [i]) := List.perm_append_comm
  change (i :: word).Perm (word ++ [i]) at hperm
  rw [ambientJet_perm (analyticAt_reverseTaylorError slot (n + 1) hf hc) hperm,
    ambientJet_append, (eventuallyEq_ambientJet heq word).eq_of_nhds]
  exact ambientJet_sub_const_mul word _
    (analyticAt_reverseTaylorError slot (n + 1)
      (analyticAt_ambientJet hf [i]) (analyticAt_ambientJet hc [i]))
    (analyticAt_reverseTaylorError slot n
      (analyticAt_ambientJet hf [slot]) (analyticAt_ambientJet hc [slot]))

/-- A uniform bound for the finitely many remaining scalar errors bounds
the actual coordinate-word error. The Taylor depths stay between the
original depth and that depth minus the word length; no loss depends on
the original Taylor depth.
Source: `05-elimination.tex:270–282,307–314,454–470`. -/
theorem abs_ambientJet_reverseTaylorError_le (slot : Fin D) (word : List (Fin D))
    (J : ℕ) (hdepth : word.length ≤ J) (K : ℝ)
    (hf : AnalyticAt ℝ f x) (hc : AnalyticAt ℝ f (transverseCenter slot x))
    (herrors : ∀ v : List (Fin D), v.length = word.length → ∀ L : ℕ,
      J ≤ L + word.length → L ≤ J →
        |reverseTaylorError slot L (ambientJet v f) x| ≤ K) :
    |ambientJet word (reverseTaylorError slot J f) x| ≤ (2 : ℝ) ^ word.length * K := by
  induction word generalizing f J with
  | nil => simpa only [ambientJet, List.length_nil, pow_zero, one_mul] using
      herrors [] rfl J (by simp) le_rfl
  | cons i word ih =>
    cases J with
    | zero => simp only [List.length_cons] at hdepth; omega
    | succ n =>
      have hmain : |ambientJet word (reverseTaylorError slot (n + 1) (ambientJet [i] f)) x| ≤
          (2 : ℝ) ^ word.length * K := by
        apply ih (n + 1) (by simpa only [List.length_cons] using Nat.le_of_succ_le hdepth)
          (analyticAt_ambientJet hf [i]) (analyticAt_ambientJet hc [i])
        intro v hv L hlow hhigh
        have hlen : (v ++ [i]).length = (i :: word).length := by simp [hv]
        simpa only [ambientJet_append] using herrors (v ++ [i]) hlen L (by
          simp only [List.length_cons]
          omega) hhigh
      have hshift : |ambientJet word (reverseTaylorError slot n (ambientJet [slot] f)) x| ≤
          (2 : ℝ) ^ word.length * K := by
        apply ih n (by simpa only [List.length_cons] using Nat.le_of_succ_le_succ hdepth)
          (analyticAt_ambientJet hf [slot]) (analyticAt_ambientJet hc [slot])
        intro v hv L hlow hhigh
        have hlen : (v ++ [slot]).length = (i :: word).length := by simp [hv]
        simpa only [ambientJet_append] using herrors (v ++ [slot]) hlen L (by
          simp only [List.length_cons]
          omega) (by omega)
      rw [ambientJet_word_reverseTaylorError slot i word n hf hc]
      have hdelta : |(if i = slot then (1 : ℝ) else 0)| ≤ 1 := by split <;> norm_num
      calc
        _ ≤ |ambientJet word (reverseTaylorError slot (n + 1) (ambientJet [i] f)) x| +
            |(if i = slot then (1 : ℝ) else 0) *
              ambientJet word (reverseTaylorError slot n (ambientJet [slot] f)) x| := abs_sub _ _
        _ ≤ (2 : ℝ) ^ word.length * K + 1 * ((2 : ℝ) ^ word.length * K) :=
          add_le_add hmain (by
            rw [abs_mul]
            exact mul_le_mul hdelta hshift (abs_nonneg _) zero_le_one)
        _ = (2 : ℝ) ^ (i :: word).length * K := by rw [List.length_cons, pow_succ]; ring

#print axioms eventuallyEq_ambientJet
#print axioms ambientJet_sub_const_mul
#print axioms ambientJet_word_reverseTaylorError
#print axioms abs_ambientJet_reverseTaylorError_le

end Hilbert16.EliminationCharts
