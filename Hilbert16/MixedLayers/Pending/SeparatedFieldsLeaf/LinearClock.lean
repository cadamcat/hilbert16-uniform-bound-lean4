import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Pending.MixedLeafBridge
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.Private
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.FlagEvaluationAdd
import Hilbert16.OneRateLayers.Pending.FlagEvaluationMul
import Hilbert16.OneRateLayers.Pending.FlagEvaluationOrdinary
import Hilbert16.Retest.ArrayAlgebra
noncomputable section

namespace Hilbert16.MixedLayers.SeparatedFieldsLeaf

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

private abbrev sa_const := @(existing% Hilbert16.MixedLayers.mlb_sa_const from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev sa_coord := @(existing% Hilbert16.MixedLayers.mlb_sa_coord from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev sa_ordinary := @(existing% Hilbert16.MixedLayers.mlb_sa_ordinary from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev sa_add := @(existing% Hilbert16.MixedLayers.mlb_sa_add from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev sa_mul := @(existing% Hilbert16.MixedLayers.mlb_sa_mul from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev sa_sum := @(existing% Hilbert16.MixedLayers.mlb_sa_sum from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev eval_sum := @(existing% Hilbert16.MixedLayers.mlb_eval_sum from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev eval_const := @(existing% Hilbert16.MixedLayers.mlb_flagEval_const from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev eval_scale := @(existing% Hilbert16.MixedLayers.mlb_flagEval_scale from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev flag_zero := @(existing% Hilbert16.MixedLayers.mlb_flagConstant_zero from Hilbert16.MixedLayers.Pending.MixedLeafBridge)

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {E : FlagChartExtension D}

def linearClockUnit (P : FlagPresentation E) (c : Space m) (i : Fin m)
    (h : ComplexSpace n → ℂ) (h₀ : Fin P.count) (r : Fin m → Fin P.count)
    (y : (Fin P.count → ℂ) × ComplexSpace n) : ℂ :=
  (c i : ℂ) * (1 + ∑ l, (if l = i then 0 else (c l : ℂ) / (c i : ℂ)) * y.1 (r l) + h y.2 * y.1 h₀)

theorem linearClockUnit_eval (P : FlagPresentation E) (c : Space m) (i : Fin m)
    (h : ComplexSpace n → ℂ) (h₀ : Fin P.count) (r : Fin m → Fin P.count)
    {V : Set (ComplexSpace n)} (hV : IsOpen V) (hb : complexify b ∈ V)
    (hh : AnalyticOnNhd ℂ h V) (hi : c i ≠ 0) (hbefore : ∀ l, l < i → c l = 0)
    (hInv : formalScale D i * P.flagEvaluation (fun y => y.1 h₀) *
      flagConstant m (fun _ => (c i : ℂ)) = 1)
    (hRatio : ∀ l, i < l → formalScale D i * P.flagEvaluation (fun y => y.1 (r l)) = formalScale D l) :
    P.SmallAnalytic (linearClockUnit P c i h h₀ r) ∧
      formalScale D i * P.flagEvaluation (linearClockUnit P c i h h₀ r) =
        (∑ l, flagConstant m (fun _ => (c l : ℂ)) * formalScale D l) +
          flagConstant m (fun t => h (complexify t)) := by
  classical
  let A₀ : ℂ := (c i : ℂ)
  let f : Fin m → (Fin P.count → ℂ) × ComplexSpace n → ℂ :=
    fun l y => (if l = i then 0 else (c l : ℂ)) * y.1 (r l)
  have hci : (c i : ℂ) ≠ 0 := by exact_mod_cast hi
  have hfun : linearClockUnit P c i h h₀ r =
      fun y => ((c i : ℂ) + ∑ l, f l y) + ((c i : ℂ) * h y.2) * y.1 h₀ := by
    funext y
    have hsum : (∑ l, (c i : ℂ) *
        ((if l = i then 0 else (c l : ℂ) / (c i : ℂ)) * y.1 (r l))) = ∑ l, f l y := by
      apply Finset.sum_congr rfl
      intro l _
      by_cases hl : l = i
      · simp [f, hl]
      · dsimp [f]
        simp only [if_neg hl]
        field_simp
    simp only [linearClockUnit, mul_add, Finset.mul_sum, mul_one]
    rw [hsum]
    ring
  have hsf : ∀ l : Fin m, P.SmallAnalytic (f l) :=
    fun l => sa_mul P (sa_const P _) (sa_coord P _)
  have hso : P.SmallAnalytic (fun y => h y.2) := sa_ordinary P h hV hb hh
  have hsc : P.SmallAnalytic (fun _ => (c i : ℂ)) := sa_const P _
  have hss : P.SmallAnalytic (fun y => ∑ l, f l y) := sa_sum P Finset.univ f (fun l _ => hsf l)
  have hsp : P.SmallAnalytic (fun y => ((c i : ℂ) * h y.2) * y.1 h₀) :=
    sa_mul P (sa_mul P hsc hso) (sa_coord P _)
  have hsa := sa_add P (sa_add P hsc hss) hsp
  refine ⟨hfun.symm ▸ hsa, ?_⟩
  have heval : P.flagEvaluation (linearClockUnit P c i h h₀ r) =
      (flagConstant m (fun _ => (c i : ℂ)) +
        ∑ l, flagConstant m (fun _ => if l = i then 0 else (c l : ℂ)) *
          P.flagEvaluation (fun y => y.1 (r l))) +
        (flagConstant m (fun _ => (c i : ℂ)) * flagConstant m (fun t => h (complexify t))) *
          P.flagEvaluation (fun y => y.1 h₀) := by
    rw [hfun, P.flagEvaluation_add (sa_add P hsc hss) hsp,
      P.flagEvaluation_add hsc hss, eval_const,
      eval_sum P Finset.univ f (fun l _ => hsf l),
      P.flagEvaluation_mul (sa_mul P hsc hso) (sa_coord P _),
      P.flagEvaluation_mul hsc hso, eval_const, P.flagEvaluation_ordinary hV hb hh]
    congr 2
    apply Finset.sum_congr rfl
    intro l _
    exact eval_scale P _ (sa_coord P _)
  have hterms : ∀ l : Fin m, formalScale D i *
      (flagConstant m (fun _ => if l = i then 0 else (c l : ℂ)) *
        P.flagEvaluation (fun y => y.1 (r l))) =
      (if l = i then 0 else flagConstant m (fun _ => (c l : ℂ)) * formalScale D l) := by
    intro l
    by_cases hli : l = i
    · simp [hli, flag_zero]
    · rw [if_neg hli]
      simp only [hli, if_false]
      rcases lt_or_gt_of_ne hli with hlt | hgt
      · simp [hbefore l hlt, flag_zero]
      · rw [mul_left_comm, hRatio l hgt]
  have hordinary : formalScale D i *
      ((flagConstant m (fun _ => (c i : ℂ)) * flagConstant m (fun t => h (complexify t))) *
        P.flagEvaluation (fun y => y.1 h₀)) = flagConstant m (fun t => h (complexify t)) := by
    linear_combination (flagConstant m (fun t => h (complexify t)) : FlagArray m n b) * hInv
  have hsum : (∑ l : Fin m, if l = i then 0 else flagConstant m (fun _ => (c l : ℂ)) * formalScale D l) =
      (∑ l, flagConstant m (fun _ => (c l : ℂ)) * formalScale D l) -
        flagConstant m (fun _ => (c i : ℂ)) * formalScale D i := by
    have hsplit : ∀ l : Fin m, (if l = i then 0 else flagConstant m (fun _ => (c l : ℂ)) * formalScale D l) =
        flagConstant m (fun _ => (c l : ℂ)) * formalScale D l -
          (if l = i then flagConstant m (fun _ => (c l : ℂ)) * formalScale D l else 0) := by
      intro l
      split_ifs <;> simp
    simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [heval, mul_add, mul_add, Finset.mul_sum, Finset.sum_congr rfl (fun l _ => hterms l), hordinary, hsum]
  ring

end Hilbert16.MixedLayers.SeparatedFieldsLeaf
