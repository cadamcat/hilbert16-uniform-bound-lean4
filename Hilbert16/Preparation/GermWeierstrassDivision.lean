import Hilbert16.Preparation.GermMaximalIdeal
import Hilbert16.Preparation.GermMonomialDivision
import Hilbert16.Preparation.Germs
import Hilbert16.Preparation.RealWeierstrassDivision
import Hilbert16.Preparation.Statements
/-!
# Weierstrass division in the real analytic germ ring

A germ regular in the last coordinate divides every analytic germ with a
finite remainder in lower powers of that coordinate. The remainder
coefficients are analytic germs in the parameter coordinates.
-/

namespace Hilbert16.Preparation

open Filter
open scoped Topology BigOperators

/-- Division by a regular germ leaves a finite remainder with parameter-germ coefficients. -/
theorem analyticGerm_weierstrassDivision {n d : ℕ}
    {f : Space (n + 1) → ℝ} (hf : AnalyticAt ℝ f 0)
    (horder : analyticOrderAt (fun t : ℝ => f (Fin.snoc (0 : Space n) t)) 0 =
      (d : ℕ∞)) (a : AnalyticGerm (n + 1)) :
    ∃ (q : AnalyticGerm (n + 1)) (c : Fin d → AnalyticGerm n),
      a = analyticGermOf f hf * q +
        ∑ k : Fin d, analyticGermExtendLast n (c k) *
          coordinateGerm (Fin.last n) ^ (k : ℕ) := by
  classical
  rcases a with ⟨a, g, hg, rfl⟩
  obtain ⟨q, c, hq, hc, hdiv⟩ := AnalyticAt.exists_real_weierstrass_division hf hg horder
  let L : Space (n + 1) →L[ℝ] Space n × ℝ :=
    (ContinuousLinearMap.pi (fun j : Fin n =>
      (ContinuousLinearMap.proj j.castSucc : Space (n + 1) →L[ℝ] ℝ))).prod
        (ContinuousLinearMap.proj (Fin.last n))
  have hL (z : Space (n + 1)) : L z = (Fin.init z, z (Fin.last n)) := rfl
  have hqFull : AnalyticAt ℝ (fun z => q (L z)) 0 :=
    hq.comp_of_eq (L.analyticAt 0) (map_zero L)
  have hLtend : Tendsto L (𝓝 (0 : Space (n + 1))) (𝓝 (0 : Space n × ℝ)) := by
    simpa only [map_zero] using L.continuous.tendsto (0 : Space (n + 1))
  have hfull : ∀ᶠ z in 𝓝 (0 : Space (n + 1)),
      g z = f z * q (L z) +
        ∑ k : Fin d, c k (Fin.init z) * z (Fin.last n) ^ (k : ℕ) := by
    filter_upwards [hLtend.eventually hdiv] with z hz
    simpa only [hL, Fin.snoc_init_self] using hz
  refine ⟨analyticGermOf (fun z => q (L z)) hqFull,
    (fun k => analyticGermOf (c k) (hc k)), ?_⟩
  have hsum :
      (∑ k : Fin d, fun z : Space (n + 1) =>
        c k (Fin.init z) * z (Fin.last n) ^ (k : ℕ)) =
      (fun z : Space (n + 1) =>
        ∑ k : Fin d, c k (Fin.init z) * z (Fin.last n) ^ (k : ℕ)) := by
    funext z
    simp only [Finset.sum_apply]
  apply Subtype.ext
  calc
    _ = ((fun z : Space (n + 1) => f z * q (L z) +
        ∑ k : Fin d, c k (Fin.init z) * z (Fin.last n) ^ (k : ℕ)) :
          Germ (𝓝 (0 : Space (n + 1))) ℝ) := Germ.coe_eq.mpr hfull
    _ = ((fun z : Space (n + 1) => f z * q (L z)) :
          Germ (𝓝 (0 : Space (n + 1))) ℝ) +
        ∑ k : Fin d, ((fun z : Space (n + 1) =>
          c k (Fin.init z) * z (Fin.last n) ^ (k : ℕ)) :
            Germ (𝓝 (0 : Space (n + 1))) ℝ) := by
      change (Germ.coeRingHom (R := ℝ) (𝓝 (0 : Space (n + 1))))
        ((fun z : Space (n + 1) => f z * q (L z)) +
          (fun z : Space (n + 1) =>
            ∑ k : Fin d, c k (Fin.init z) * z (Fin.last n) ^ (k : ℕ))) = _
      rw [map_add, ← hsum, map_sum]
      rfl
    _ = _ := by
      change _ = (analyticGermRing (n + 1)).subtype
        (analyticGermOf f hf * analyticGermOf (fun z => q (L z)) hqFull +
          ∑ k : Fin d, analyticGermExtendLast n (analyticGermOf (c k) (hc k)) *
            coordinateGerm (Fin.last n) ^ (k : ℕ))
      rw [map_add, map_mul, map_sum]
      congr 1

end Hilbert16.Preparation
