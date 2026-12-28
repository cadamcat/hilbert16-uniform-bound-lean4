import Hilbert16.MixedLayers.FastJointSeries
import Hilbert16.MixedLayers.FastLinearEquation
import Hilbert16.MixedLayers.FastSeries
/-!
# Lifting fast series to joint series is multiplicative
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Coefficientwise (`ser_ext`, `cf_liftF`, `MvPowerSeries.coeff_mul`): a joint
index `ν` splits as `ν = a + b` over the antidiagonal; if `ν (Fin.last n) = 0` then both parts
have last coordinate `0`, and the antidiagonal of `ν` corresponds bijectively to the
antidiagonal of its fast part (`Finset.sum_nbij'` with `Fin.append`/restriction, or
`Finsupp.antidiagonal` via `Finsupp.comapDomain`); terms with `a (last) ≠ 0` or `b (last) ≠ 0`
vanish. If `ν (Fin.last n) ≠ 0` every term has a factor with nonzero last coordinate, so the
product coefficient is `0`. -/

private lemma coeff_liftF {n : ℕ} (s : FastSeries n) (d : Fin (n + 1) →₀ ℕ) :
    MvPowerSeries.coeff d (liftF s) =
      if d (Fin.last n) = 0 then cf s (fun i => d (Fin.castAdd 1 i)) else 0 := by
  have h := cf_liftF s (⇑d)
  rw [cf, Finsupp.equivFunOnFinite_symm_coe] at h
  exact h

private lemma coeff_liftF_of_last_ne_zero {n : ℕ} (s : FastSeries n) (d : Fin (n + 1) →₀ ℕ)
    (h : d (Fin.last n) ≠ 0) : MvPowerSeries.coeff d (liftF s) = 0 := by
  rw [coeff_liftF]
  split_ifs with hd
  · exact False.elim (h hd)
  · rfl

private lemma not_mem_range_castAddEmb (n : ℕ) :
    Fin.last n ∉ Set.range (Fin.castAddEmb 1 : Fin n ↪ Fin (n + 1)) := by
  rintro ⟨i, hi⟩
  have hlt := Fin.castSucc_lt_last i
  change Fin.castSucc i = Fin.last n at hi
  exact ne_of_lt hlt hi

private lemma coeff_embDomain_liftF {n : ℕ} (s : FastSeries n) (q : Fin n →₀ ℕ) :
    MvPowerSeries.coeff (Finsupp.embDomain (Fin.castAddEmb 1) q) (liftF s) =
      MvPowerSeries.coeff q s := by
  rw [coeff_liftF]
  have hlast : (Finsupp.embDomain (Fin.castAddEmb 1) q) (Fin.last n) = 0 :=
    Finsupp.embDomain_of_notMem_range (Fin.castAddEmb 1) q _ (not_mem_range_castAddEmb n)
  rw [hlast]
  split_ifs with hd
  · have hcast : (fun i => (Finsupp.embDomain (Fin.castAddEmb 1) q) (Fin.castAdd 1 i)) = ⇑q := by
      funext i
      rw [← Fin.castAddEmb_apply 1 i]
      exact Finsupp.embDomain_apply_self (Fin.castAddEmb 1) q i
    rw [hcast, cf, Finsupp.equivFunOnFinite_symm_coe]
  · contradiction

private lemma embDomain_castAddEmb_eq {n : ℕ} (ν : Fin (n + 1) → ℕ)
    (hν : ν (Fin.last n) = 0) :
    Finsupp.equivFunOnFinite.symm ν =
      Finsupp.embDomain (Fin.castAddEmb 1)
        (Finsupp.equivFunOnFinite.symm (fun i => ν (Fin.castAdd 1 i))) := by
  apply Finsupp.ext
  intro x
  refine Fin.addCases (fun j => ?_) (fun j => ?_) x
  · rw [← Fin.castAddEmb_apply 1 j, Finsupp.embDomain_apply_self]
    rfl
  · have hj : j = 0 := Fin.subsingleton_one.elim j 0
    subst hj
    rw [show Fin.natAdd n (0 : Fin 1) = Fin.last n from rfl]
    have h1 : (Finsupp.equivFunOnFinite.symm ν) (Fin.last n) = 0 := hν
    rw [h1]
    exact (Finsupp.embDomain_of_notMem_range (Fin.castAddEmb 1) _ _
      (not_mem_range_castAddEmb n)).symm

/-- Lifting is multiplicative. -/
theorem liftF_mul {n : ℕ} (s t : FastSeries n) : liftF (s * t) = liftF s * liftF t := by
  apply ser_ext
  intro ν
  rw [cf_liftF]
  split_ifs with h
  · set μ := fun i => ν (Fin.castAdd 1 i)
    let e : Fin n ↪ Fin (n + 1) := Fin.castAddEmb 1
    let E : (Fin n →₀ ℕ) → (Fin (n + 1) →₀ ℕ) := Finsupp.embDomain e
    have heq : Finsupp.equivFunOnFinite.symm ν = E (Finsupp.equivFunOnFinite.symm μ) :=
      embDomain_castAddEmb_eq ν h
    simp only [cf]
    rw [heq]
    rw [MvPowerSeries.coeff_mul (φ := liftF s) (ψ := liftF t)]
    rw [← Finsupp.image_prodMap_embDomain_antidiagonal e (Finsupp.equivFunOnFinite.symm μ)]
    have hinj : (Prod.map E E).Injective :=
      Prod.map_injective.mpr ⟨Finsupp.embDomain_injective e, Finsupp.embDomain_injective e⟩
    rw [Finset.sum_image hinj.injOn]
    rw [Finset.sum_congr rfl (fun q _ =>
      congr_arg₂ (· * ·) (coeff_embDomain_liftF s q.1) (coeff_embDomain_liftF t q.2))]
    rw [← MvPowerSeries.coeff_mul]
  · simp only [cf]
    rw [MvPowerSeries.coeff_mul]
    refine (Finset.sum_eq_zero fun p hp => ?_).symm
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hsum : p.1 (Fin.last n) + p.2 (Fin.last n) = ν (Fin.last n) := by
      have hval := congr_arg (fun (f : Fin (n + 1) →₀ ℕ) => f (Fin.last n)) hp
      rwa [Finsupp.add_apply] at hval
    by_cases hp1 : p.1 (Fin.last n) = 0
    · have hp2 : p.2 (Fin.last n) ≠ 0 := by
        intro hp2_zero
        rw [hp1, hp2_zero, add_zero] at hsum
        exact h hsum.symm
      rw [coeff_liftF_of_last_ne_zero t p.2 hp2, mul_zero]
    · rw [coeff_liftF_of_last_ne_zero s p.1 hp1, zero_mul]

end Hilbert16.MixedLayers
