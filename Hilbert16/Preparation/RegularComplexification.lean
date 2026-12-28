import Hilbert16.Preparation.ComplexificationOrder
import Hilbert16.Preparation.LocalComplexification
import Hilbert16.Preparation.Statements
/-!
# Complexification in regular coordinates

A real analytic function regular in its last coordinate extends to a complex
parameter-product germ with the same finite order on the coordinate axis.
-/

namespace Hilbert16.Preparation

open Filter
open scoped Topology

/-- Complexification in parameter-product coordinates preserves the regular axis order. -/
theorem AnalyticAt.exists_regular_complexification {n d : ℕ}
    {f : Space (n + 1) → ℝ} (hf : AnalyticAt ℝ f 0)
    (horder : analyticOrderAt (fun t : ℝ => f (Fin.snoc (0 : Space n) t)) 0 =
      (d : ℕ∞)) :
    ∃ F : ((Fin n → ℂ) × ℂ) → ℂ, AnalyticAt ℂ F 0 ∧
      (∀ᶠ (z : Space (n + 1)) in 𝓝 0,
        F ((fun j : Fin n => (z j.castSucc : ℂ)), (z (Fin.last n) : ℂ)) =
          (f z : ℂ)) ∧
      analyticOrderAt (fun t : ℂ => F (0, t)) 0 = (d : ℕ∞) := by
  obtain ⟨G, hG, hext⟩ := AnalyticAt.exists_complexification hf
  let J : ((Fin n → ℂ) × ℂ) →L[ℂ] (Fin (n + 1) → ℂ) :=
    ContinuousLinearMap.pi
      (Fin.snoc (fun j : Fin n =>
        (ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ).comp
          (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ))
        (ContinuousLinearMap.snd ℂ (Fin n → ℂ) ℂ))
  have hJ (p : (Fin n → ℂ) × ℂ) : J p = Fin.snoc p.1 p.2 := by
    ext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [J, ContinuousLinearMap.pi_apply]
    · simp [J, ContinuousLinearMap.pi_apply]
  let F : ((Fin n → ℂ) × ℂ) → ℂ := fun p => G (J p)
  have hF : AnalyticAt ℂ F 0 :=
    hG.comp_of_eq (J.analyticAt 0) (map_zero J)
  have hsplit (z : Space (n + 1)) :
      J ((fun j : Fin n => (z j.castSucc : ℂ)), (z (Fin.last n) : ℂ)) =
        (fun j : Fin (n + 1) => (z j : ℂ)) := by
    rw [hJ]
    ext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp
    · simp
  have hfull : ∀ᶠ (z : Space (n + 1)) in 𝓝 0,
      F ((fun j : Fin n => (z j.castSucc : ℂ)), (z (Fin.last n) : ℂ)) =
        (f z : ℂ) := by
    filter_upwards [hext] with z hz
    change G (J ((fun j : Fin n => (z j.castSucc : ℂ)),
      (z (Fin.last n) : ℂ))) = (f z : ℂ)
    rw [hsplit]
    exact hz
  let A : ℝ →L[ℝ] Space (n + 1) :=
    ContinuousLinearMap.pi
      (Fin.snoc (0 : Fin n → ℝ →L[ℝ] ℝ) (ContinuousLinearMap.id ℝ ℝ))
  have hA (t : ℝ) : A t = Fin.snoc (0 : Space n) t := by
    ext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [A, ContinuousLinearMap.pi_apply]
    · simp [A, ContinuousLinearMap.pi_apply]
  have hAr : AnalyticAt ℝ (fun t : ℝ => f (Fin.snoc (0 : Space n) t)) 0 := by
    have hh : AnalyticAt ℝ (fun t => f (A t)) 0 :=
      hf.comp_of_eq (A.analyticAt 0) (map_zero A)
    simpa only [hA] using hh
  have hFc : AnalyticAt ℂ (fun t : ℂ => F (0, t)) 0 :=
    hF.comp_of_eq ((ContinuousLinearMap.inr ℂ (Fin n → ℂ) ℂ).analyticAt 0)
      (map_zero (ContinuousLinearMap.inr ℂ (Fin n → ℂ) ℂ))
  have hAtend : Tendsto A (𝓝 (0 : ℝ)) (𝓝 (0 : Space (n + 1))) := by
    simpa only [map_zero] using A.continuous.tendsto (0 : ℝ)
  have haxis_ext : ∀ᶠ (t : ℝ) in 𝓝 0,
      F (0, (t : ℂ)) = (f (Fin.snoc (0 : Space n) t) : ℂ) := by
    filter_upwards [hAtend.eventually hfull] with t ht
    have hbase : (fun j : Fin n => ((A t) j.castSucc : ℂ)) =
        (0 : Fin n → ℂ) := by
      ext j
      simp [hA]
    rw [hbase, hA, Fin.snoc_last] at ht
    exact ht
  exact ⟨F, hF, hfull, analyticOrderAt_complexification hAr hFc haxis_ext horder⟩

end Hilbert16.Preparation
