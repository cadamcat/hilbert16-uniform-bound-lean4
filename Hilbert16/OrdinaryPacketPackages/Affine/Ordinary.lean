import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagPaths.DerivBounds
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
/-!
# Ordinary tests under an affine ordinary change

An ordinary test of the old germ point is carried to the new germ point by the
inverse affine change. Its real reference path is the image of the old one, so
its positive real jets are fixed linear combinations of the old jets.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

variable {n : ℕ}

theorem iteratedDerivWithin_sum_const_mul {U : Set ℝ} (hU : UniqueDiffOn ℝ U) {u : ℝ}
    (hu : u ∈ U) {a : ℕ} {ι : Type} (s : Finset ι) (c : ι → ℂ) {g : ι → ℝ → ℂ}
    (hg : ∀ i, ContDiffOn ℝ ⊤ (g i) U) :
    iteratedDerivWithin a (fun v => ∑ i ∈ s, c i * g i v) U u =
      ∑ i ∈ s, c i * iteratedDerivWithin a (g i) U u := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact iteratedDerivWithin_fun_const_zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have h1 : ContDiffWithinAt ℝ a (fun v => c i * g i v) U u :=
      ((hg i).contDiffWithinAt hu).const_smul (c i) |>.of_le le_top
    have h2 : ContDiffWithinAt ℝ a (fun v => ∑ j ∈ s, c j * g j v) U u := by
      have : ContDiffOn ℝ ⊤ (fun v => ∑ j ∈ s, c j * g j v) U :=
        ContDiffOn.sum fun j _ => contDiffOn_const.mul (hg j)
      exact (this.contDiffWithinAt hu).of_le le_top
    rw [show (fun v => c i * g i v + ∑ j ∈ s, c j * g j v) =
      (fun v => c i * g i v) + (fun v => ∑ j ∈ s, c j * g j v) from rfl,
      iteratedDerivWithin_add hu hU h1 h2, ih,
      iteratedDerivWithin_const_mul hu hU (c i) (((hg i).contDiffWithinAt hu).of_le le_top)]

theorem clm_apply_eq_sum (M : Space n →L[ℝ] Space n) (x : Space n) (j : Fin n) :
    M x j = ∑ i, M (Pi.single i 1) j * x i := by
  have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) := by
    ext l
    simp [Finset.sum_apply, Pi.single_apply, apply_ite]
  conv_lhs => rw [hx]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Positive real jets of an affine image of a path are the corresponding
combinations of the jets of the coordinates, on an open set where the
coordinates are smooth. -/
theorem realJet_affine_image {U : Set ℝ} (hU : IsOpen U) {u : ℝ} (hu : u ∈ U)
    {r : ℝ → Space n} (hr : ∀ i, ContDiffOn ℝ ⊤ (fun v => (r v i : ℂ)) U)
    (d : Space n) (M : Space n →L[ℝ] Space n) (j : Fin n) {a : ℕ} (ha : 0 < a) :
    realJet a (fun v => (((d + M (r v)) j : ℝ) : ℂ)) u =
      ∑ i, ((M (Pi.single i 1) j : ℝ) : ℂ) * realJet a (fun v => (r v i : ℂ)) u := by
  have hfun : (fun v => (((d + M (r v)) j : ℝ) : ℂ)) =
      fun v => (d j : ℂ) + ∑ i, ((M (Pi.single i 1) j : ℝ) : ℂ) * (r v i : ℂ) := by
    funext v
    rw [Pi.add_apply, clm_apply_eq_sum]
    push_cast
    rfl
  rw [hfun, Hilbert16.FlagPaths.realJet_eq_iteratedDeriv,
    ← iteratedDerivWithin_of_isOpen hU hu, iteratedDerivWithin_const_add ha,
    iteratedDerivWithin_sum_const_mul hU.uniqueDiffOn hu _ _ hr]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedDerivWithin_of_isOpen hU hu, Hilbert16.FlagPaths.realJet_eq_iteratedDeriv]

theorem complexAffineOrdinary_star (b c : Space n) (L : Space n ≃L[ℝ] Space n)
    (z : ComplexSpace n) :
    complexAffineOrdinary b c L (fun j => star (z j)) =
      fun j => star (complexAffineOrdinary b c L z j) := by
  funext j
  simp only [complexAffineOrdinary, Pi.add_apply, complexOrdinaryLinear_apply, star_add,
    star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]

/-- The real points of the domain of an ordinary test, where its reference path
is the restriction of the holomorphic path. -/
def testRealDomain {b : Space n} {N : ℕ} (T : OrdinaryTest n b N) : Set ℝ :=
  {u | (u : ℂ) ∈ T.domain}

theorem testRealDomain_open {b : Space n} {N : ℕ} (T : OrdinaryTest n b N) :
    IsOpen (testRealDomain T) :=
  T.domain_open.preimage Complex.continuous_ofReal

theorem testReference_smooth {b : Space n} {N : ℕ} (T : OrdinaryTest n b N)
    (i : Fin n) : ContDiffOn ℝ ⊤ (fun v => (T.real_reference v i : ℂ)) (testRealDomain T) := by
  have h : ContDiffOn ℝ ⊤ (fun v : ℝ => T.value (v : ℂ) i) (testRealDomain T) := by
    have han : AnalyticOnNhd ℝ (fun v : ℝ => T.value (v : ℂ) i) (testRealDomain T) := by
      intro v hv
      have h1 : AnalyticAt ℂ (fun w => T.value w i) (v : ℂ) :=
        ((ContinuousLinearMap.proj i : ComplexSpace n →L[ℂ] ℂ).analyticAt _).comp (T.holomorphic _ hv)
      exact h1.restrictScalars.comp (Complex.ofRealCLM.analyticAt v)
    exact han.contDiffOn (testRealDomain_open T).uniqueDiffOn
  refine h.congr fun v hv => ?_
  rw [T.real_agreement v hv]

theorem testForward_real {b : Space n} {N : ℕ} (T : OrdinaryTest n b N) (u : ℝ)
    (hu : T.start < u) : u ∈ (testRealDomain T) :=
  T.forward_domain u (by simpa using hu) (by simpa using T.halfWidth_positive)

/-- Carry an ordinary test to the new germ point by the inverse affine change. -/
def affineOrdinaryTest (b c : Space n) (L : Space n ≃L[ℝ] Space n) {N : ℕ}
    (T : OrdinaryTest n b N) : OrdinaryTest n c N where
  domain := T.domain
  domain_open := T.domain_open
  value z := complexAffineOrdinary c b L.symm (T.value z)
  holomorphic := (complexAffineOrdinary_analytic c b L.symm univ).comp T.holomorphic
    (mapsTo_univ _ _)
  real_symmetric := by
    intro z hz hzs
    rw [T.real_symmetric z hz hzs, complexAffineOrdinary_star]
  start := T.start
  halfWidth := T.halfWidth
  halfWidth_positive := T.halfWidth_positive
  forward_domain := T.forward_domain
  real_reference u := affineOrdinaryMap c b L.symm (T.real_reference u)
  real_agreement := by
    intro u hu
    rw [T.real_agreement u hu, complexAffineOrdinary_real]
  return_to_germ := by
    have hcont := (complexAffineOrdinary_continuous c b L.symm).tendsto (fun j => (b j : ℂ))
    rw [complexAffineOrdinary_real, affineOrdinaryMap_base] at hcont
    exact hcont.comp T.return_to_germ
  slow_jets := by
    intro j a ha haN
    have hlim : Tendsto (fun u => ∑ i, ((L.symm.toContinuousLinearMap (Pi.single i 1) j : ℝ) : ℂ) *
        realJet a (fun v => (T.real_reference v i : ℂ)) u) atTop (𝓝 0) := by
      have := tendsto_finset_sum (Finset.univ : Finset (Fin n)) fun i _ =>
        (T.slow_jets i a ha haN).const_mul ((L.symm.toContinuousLinearMap (Pi.single i 1) j : ℝ) : ℂ)
      simpa using this
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop T.start] with u hu
    exact (realJet_affine_image (testRealDomain_open T) (testForward_real T u hu) (testReference_smooth T)
      (c - L.symm b) L.symm.toContinuousLinearMap j ha).symm

end Hilbert16.OrdinaryPacketPackages
