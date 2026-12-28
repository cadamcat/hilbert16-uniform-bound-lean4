import Hilbert16.Preparation.DefinableArithmetic
import Hilbert16.Preparation.DefinableComposition
import Hilbert16.Preparation.DefinableCoordinates
import Hilbert16.Preparation.DefinableFunctions
import Hilbert16.Preparation.DefinablePolynomialFamilies
import Hilbert16.Preparation.FarPreparedFamilyCenterChange
import Hilbert16.Preparation.GeneralPreparedFamilyCenterChange
import Hilbert16.Preparation.PreparedFamilyRestriction
import Hilbert16.Preparation.PreparedPairComparability
import Hilbert16.Preparation.Statements
/-!
# Recentering on structural pieces

The near and far recentering radii apply cleanly on pieces where their
hypotheses hold for structural reasons: where the two centers agree on
the base, the near-center bound holds for every radius, so the family
recenters with full exponents; where the first distance vanishes, the
far bound holds for every radius, so the family recenters with zero
exponents. General near/far/middle splits need a uniform radius over
subdomains and are left open.
-/

namespace Hilbert16.Preparation

open Set

/-- On the cylinder where two centers agree on the base, the second
family recenters onto the first center with full exponents. -/
theorem exists_recenter_on_agreeing_centers {n N M : ℕ}
    {C : Set (Space (n + 1))}
    {f : Fin N → Space (n + 1) → ℝ}
    {g : Fin M → Space (n + 1) → ℝ}
    (P : PreparedFamily C f) (Q : PreparedFamily C g)
    (hC : GloballySubanalytic C) :
    let S0 : Set (Space (n + 1)) :=
      {z | z ∈ C ∧ Q.center (Fin.init z) - P.center (Fin.init z) = 0}
    Nonempty {R : PreparedFamily S0 g // R.center = P.center} := by
  classical
  have hbase : GloballySubanalytic (parameterBase C) :=
    GloballySubanalytic.projection hC
  have hmaps : MapsTo Fin.init C (parameterBase C) := by
    rintro z hz
    exact ⟨z (Fin.last n), by simpa only [Fin.snoc_init_self] using hz⟩
  have hinit (j : Fin n) :
      GloballySubanalyticOn C (fun z => (Fin.init z) j) := by
    have h := GloballySubanalyticOn.coordinate hC j.castSucc
    refine h.congr (fun z _ => ?_)
    simp only [Fin.init_def]
  have hQC : GloballySubanalyticOn C (fun z => Q.center (Fin.init z)) :=
    Q.centerDefinable.comp hC Fin.init (fun j => hinit j) hmaps
  have hPC : GloballySubanalyticOn C (fun z => P.center (Fin.init z)) :=
    P.centerDefinable.comp hC Fin.init (fun j => hinit j) hmaps
  have hdelta : GloballySubanalyticOn C
      (fun z => Q.center (Fin.init z) - P.center (Fin.init z)) := by
    have hneg : GloballySubanalyticOn C (fun z => -P.center (Fin.init z)) :=
      ((GloballySubanalyticOn.const hC (-1)).mul hPC hC).congr
        (fun z _ => by simp only [neg_one_mul])
    exact (hQC.add hneg hC).congr (fun z _ => by rw [sub_eq_add_neg])
  have hS0 : GloballySubanalytic
      {z : Space (n + 1) | z ∈ C ∧
        Q.center (Fin.init z) - P.center (Fin.init z) = 0} :=
    hdelta.eq_const 0
  have hsub : {z : Space (n + 1) | z ∈ C ∧
      Q.center (Fin.init z) - P.center (Fin.init z) = 0} ⊆ C :=
    fun _ hz => hz.1
  obtain ⟨ρ, hρ0, _hρ1, himp⟩ :=
    PreparedFamily.exists_recenter_radius (P.restrict hS0 hsub)
      (Q.restrict hS0 hsub) hS0
  refine himp ?_
  intro z hz
  have hzero : (Q.restrict hS0 hsub).center (Fin.init z) -
      (P.restrict hS0 hsub).center (Fin.init z) = 0 := hz.2
  rw [hzero, abs_zero]
  exact mul_nonneg (le_of_lt hρ0) (abs_nonneg _)

/-- On a subdomain where the first distance vanishes and the centers
keep a constant strict sign, the second family recenters onto the first
center with zero exponents. -/
theorem exists_far_recenter_on_thin_locus {n N M : ℕ}
    {C D : Set (Space (n + 1))}
    {f : Fin N → Space (n + 1) → ℝ}
    {g : Fin M → Space (n + 1) → ℝ}
    (P : PreparedFamily C f) (Q : PreparedFamily C g)
    (hD : GloballySubanalytic D) (hDC : D ⊆ C)
    (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hsep : ∀ p ∈ parameterBase D,
      0 < s * (Q.center p - P.center p))
    (hthin : ∀ z ∈ D,
      z (Fin.last n) - P.center (Fin.init z) = 0) :
    Nonempty {R : PreparedFamily D g //
      R.center = P.center ∧ ∀ i, R.exponent i = 0} := by
  classical
  have hsep' : ∀ p ∈ parameterBase D,
      0 < s * ((Q.restrict hD hDC).center p -
        (P.restrict hD hDC).center p) := hsep
  obtain ⟨ρ, hρ0, _hρ1, himp⟩ :=
    PreparedFamily.exists_recenter_far_radius (P.restrict hD hDC)
      (Q.restrict hD hDC) hD s hs hsep'
  refine himp ?_
  intro z hz
  have hzero : z (Fin.last n) -
      (P.restrict hD hDC).center (Fin.init z) = 0 := hthin z hz
  rw [hzero, abs_zero]
  exact mul_nonneg (le_of_lt hρ0) (abs_nonneg _)

end Hilbert16.Preparation
