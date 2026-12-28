import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.ProfiledValues
namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint Filter
open scoped Topology

private theorem profiled_fderiv_smul (f : ℝ → ℂ) (c : ℂ) (x : ℝ) :
    fderiv ℝ (fun y => c • f y) x = c • fderiv ℝ f x := by
  by_cases hc : c = 0
  · subst c
    rw [show (fun y : ℝ => (0 : ℂ) • f y) = fun _ => (0 : ℂ) from by ext; simp]
    change fderiv ℝ (Function.const ℝ (0 : ℂ)) x = _
    rw [fderiv_const]
    exact (zero_smul ℂ (fderiv ℝ f x)).symm
  · by_cases hf : DifferentiableAt ℝ f x
    · exact fderiv_const_smul hf c
    · have hnot : ¬DifferentiableAt ℝ (fun y => c • f y) x := by
        intro h
        have h' := h.const_smul c⁻¹
        have heq : (fun y : ℝ => c⁻¹ • (c • f y)) = f := by
          ext y; change c⁻¹ * (c * f y) = f y; rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
        exact hf (heq ▸ h')
      rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hnot]
      change (0 : ℝ →L[ℝ] ℂ) = c • (0 : ℝ →L[ℝ] ℂ)
      exact ContinuousLinearMap.ext (fun y => by simp)
private theorem profiled_realJet_succ (n : ℕ) (f : ℝ → ℂ) :
    realJet (n + 1) f = deriv (realJet n f) := Function.iterate_succ_apply' deriv n f
/-- Every real affine profile jet retains the scalar jet, including order zero.
Source: 04-calculus.tex:725–729,746–784. -/
theorem profiled_realJet_affine (f : ℝ → ℂ) (c d : ℂ) :
    ∀ n u, realJet n (fun v => c + d • f v) u = (if n = 0 then c else 0) + d • realJet n f u := by
  intro n
  induction n with
  | zero => intro u; simp [realJet]
  | succ n ih =>
    intro u
    have hlocal : (fun v => realJet n (fun w => c + d • f w) v) =ᶠ[𝓝 u]
        fun v => (if n = 0 then c else 0) + d • realJet n f v := Filter.Eventually.of_forall ih
    have hderiv : deriv (fun v => (if n = 0 then c else 0) + d • realJet n f v) u =
        d • deriv (realJet n f) u := by
      change (fderiv ℝ (fun v => (if n = 0 then c else 0) + d • realJet n f v) u) 1 = _
      rw [fderiv_const_add, profiled_fderiv_smul]
      simp
    calc
      realJet (n + 1) (fun v => c + d • f v) u = deriv (realJet n (fun v => c + d • f v)) u :=
        congrFun (profiled_realJet_succ n (fun v => c + d • f v)) u
      _ = deriv (fun v => (if n = 0 then c else 0) + d • realJet n f v) u := hlocal.deriv_eq
      _ = d • deriv (realJet n f) u := hderiv
      _ = (if n + 1 = 0 then c else 0) + d • realJet (n + 1) f u := by
        rw [profiled_realJet_succ]; simp
/-- A finite Taylor polynomial commutes with the fixed affine profile map.
Source: 04-calculus.tex:725–729,746–784. -/
theorem profiled_realTaylor_affine (M : ℕ) (f : ℝ → ℂ) (c d : ℂ)
    (u v : ℝ) : realTaylor M (fun w => c + d • f w) u v = c + d • realTaylor M f u v := by
  classical
  let coeff : ℕ → ℂ := fun h => (Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ)
  have hconstant : ∑ h ∈ Finset.range (M + 1), coeff h * (if h = 0 then c else 0) = c := by
    rw [Finset.sum_eq_single 0 (by
      intro h hh hne
      simp [hne]) (by simp)]
    simp [coeff]
  unfold realTaylor
  calc
    (∑ h ∈ Finset.range (M + 1),
        (Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) * realJet h (fun w => c + d • f w) u) =
      ∑ h ∈ Finset.range (M + 1),
        ((Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) * (if h = 0 then c else 0) +
          (Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) * (d • realJet h f u)) := by
        apply Finset.sum_congr rfl
        intro h hh
        rw [profiled_realJet_affine]
        simp only [mul_add]
    _ = c + d • ∑ h ∈ Finset.range (M + 1),
        (Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) * realJet h f u := by
        rw [Finset.sum_add_distrib]
        have hconstant' : ∑ h ∈ Finset.range (M + 1),
            (Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) * (if h = 0 then c else 0) = c := by
          simpa [coeff] using hconstant
        rw [hconstant']
        congr 1
        calc
          (∑ h ∈ Finset.range (M + 1),
              (Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) * (d • realJet h f u)) =
            ∑ h ∈ Finset.range (M + 1), d *
              ((Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) * realJet h f u) := by
                apply Finset.sum_congr rfl
                intro h hh
                simp [smul_eq_mul]
                ring
          _ = d * ∑ h ∈ Finset.range (M + 1),
              (Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) * realJet h f u := by
                rw [Finset.mul_sum]
          _ = d • ∑ h ∈ Finset.range (M + 1),
              (Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) * realJet h f u := by
                rw [smul_eq_mul]
/-- Define value and real reference by the common scalar formula, domain by its intersection with the forward half-plane, start by max and width unchanged. Transport analyticity, reality, individual return and scalar finite real jets/Taylor remainder by finite affine combinations. Retain the same region and forward functions.
Source: 04-calculus.tex:717–729,743–784. -/
theorem profiledOrdinary_family : ProfiledOrdinaryFamilyStatement := by
  intro ι d N M m b target scalar region forward anchor K hK htarget scalarControl
  classical
  let realReference := fun i (u : ℝ) j =>
    b j + (scalar i).real_reference u 0 * (target i j - b j)
  let scalarReference := fun i (u : ℝ) =>
    ((scalar i).real_reference u 0 : ℂ)
  have hAffineReference : ∀ i j, (fun w : ℝ => ((realReference i w j : ℝ) : ℂ)) =
      fun w => (b j : ℂ) + ((target i j - b j : ℝ) : ℂ) • scalarReference i w := by
    intro i j; funext w; simp [realReference, scalarReference, smul_eq_mul]; ring
  let tests : ι → OrdinaryTest d b N := fun i =>
    { domain := (scalar i).domain ∩ {z | forward i < z.re}
      domain_open := (scalar i).domain_open.inter
        (isOpen_lt continuous_const Complex.continuous_re)
      value := fun z => profiledOrdinaryValue b (target i) ((scalar i).value z 0)
      holomorphic := by
        intro z hz
        apply analyticAt_pi_iff.mpr
        intro j
        change AnalyticAt ℂ (fun w => (b j : ℂ) + (scalar i).value w 0 * (((target i j : ℝ) : ℂ) - (b j : ℂ))) z
        exact analyticAt_const.add ((analyticAt_pi_iff.mp ((scalar i).holomorphic z hz.1) 0).mul analyticAt_const)
      real_symmetric := by
        intro z hz hzs; funext j
        have hscalar := congrFun ((scalar i).real_symmetric z hz.1 hzs.1) 0
        simp only [profiledOrdinaryValue, star_add, star_mul, star_sub, hscalar]
        rw [show star (b j : ℂ) = (b j : ℂ) from Complex.conj_ofReal _,
          show star (target i j : ℂ) = (target i j : ℂ) from Complex.conj_ofReal _]
        ring
      start := max (scalar i).start (forward i)
      halfWidth := (scalar i).halfWidth
      halfWidth_positive := (scalar i).halfWidth_positive
      forward_domain := by
        intro z hs hw
        exact ⟨(scalar i).forward_domain z (lt_of_le_of_lt (le_max_left _ _) hs) hw,
          lt_of_le_of_lt (le_max_right _ _) hs⟩
      real_reference := realReference i
      real_agreement := by
        intro u hu; funext j
        have hs := congrFun ((scalar i).real_agreement u hu.1) (0 : Fin 1)
        simp only [profiledOrdinaryValue, realReference, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, hs]
      return_to_germ := by
        let affine : ComplexSpace 1 → ComplexSpace d := fun x j =>
          profiledOrdinaryValue b (target i) (x 0) j
        have hcont : Continuous affine := by
          apply continuous_pi
          intro j
          change Continuous (fun x : ComplexSpace 1 => (b j : ℂ) + x 0 * (((target i j : ℝ) : ℂ) - (b j : ℂ)))
          exact continuous_const.add ((continuous_apply (0 : Fin 1)).mul continuous_const)
        have hlim := (hcont.tendsto (0 : ComplexSpace 1)).comp (scalar i).return_to_germ
        have hfun : (fun u : ℝ => affine ((scalar i).value (u : ℂ))) =
            fun u : ℝ => profiledOrdinaryValue b (target i) ((scalar i).value (u : ℂ) 0) := by
          funext u j; simp [affine, profiledOrdinaryValue]
        have hbase : affine (0 : ComplexSpace 1) = fun j => (b j : ℂ) := by funext j; simp [affine, profiledOrdinaryValue]
        rw [← hfun, ← hbase]
        exact hlim
      slow_jets := by
        intro j a ha haN
        let c : ℂ := (b j : ℂ)
        let δ : ℂ := ((target i j - b j : ℝ) : ℂ)
        have hscalar := (scalar i).slow_jets 0 a ha haN
        have hlimit := Filter.Tendsto.const_mul δ hscalar
        have hEq : (fun u : ℝ => realJet a (fun v => ((realReference i v j : ℝ) : ℂ)) u) =
            fun u => δ * realJet a (scalarReference i) u := by
          funext u
          rw [hAffineReference i j, profiled_realJet_affine]
          simp [ha.ne', δ, smul_eq_mul]
        change Tendsto (fun u : ℝ => realJet a (fun v => ((realReference i v j : ℝ) : ℂ)) u)
          atTop (𝓝 0)
        rw [hEq]
        simpa [scalarReference] using hlimit }
  have hdelta : ∀ i j, ‖((target i j - b j : ℝ) : ℂ)‖ ≤ K := by
    intro i j
    calc ‖((target i j - b j : ℝ) : ℂ)‖ = ‖target i j - b j‖ := Complex.norm_real _
      _ = ‖(target i - b) j‖ := by simp
      _ ≤ ‖target i - b‖ := norm_le_pi_norm _ _
      _ ≤ K := htarget i
  have hbcoord : ∀ j, ‖(b j : ℂ)‖ ≤ ‖b‖ := fun j => by simpa using (norm_le_pi_norm b j)
  have hJet : ∀ i j a u, realJet a (fun v => ((realReference i v j : ℝ) : ℂ)) u =
      (if a = 0 then (b j : ℂ) else 0) + ((target i j - b j : ℝ) : ℂ) • realJet a (scalarReference i) u := by
    intro i j a u; rw [hAffineReference i j]
    exact profiled_realJet_affine (scalarReference i) (b j : ℂ) ((target i j - b j : ℝ) : ℂ) a u
  have hTaylor : ∀ i j u v, realTaylor M (fun w => ((realReference i w j : ℝ) : ℂ)) u v =
      (b j : ℂ) + ((target i j - b j : ℝ) : ℂ) • realTaylor M (scalarReference i) u v := by
    intro i j u v; rw [hAffineReference i j]
    exact profiled_realTaylor_affine M (scalarReference i) (b j : ℂ) ((target i j - b j : ℝ) : ℂ) u v
  let bound : ℝ := 1 + ‖b‖ + K * scalarControl.constant
  let jets : ℝ → VanishingModulus := fun L =>
    { value := fun u => K * (scalarControl.smallJets L).value u
      nonnegative := fun u => mul_nonneg hK ((scalarControl.smallJets L).nonnegative u)
      tends_zero := by
        simpa using Filter.Tendsto.const_mul K (scalarControl.smallJets L).tends_zero }
  refine ⟨{
    test := tests
    domain := by intro i; rfl
    start := by intro i; rfl
    halfWidth := by intro i; rfl
    value := by intro i z; rfl
    reference := by intro i u j; rfl
    control := {
      constant := bound
      constant_positive := by
        have hmul : 0 ≤ K * scalarControl.constant :=
          mul_nonneg hK scalarControl.constant_positive.le
        dsimp [bound]
        linarith [norm_nonneg b]
      smallJets := jets
      real_jet_bound := by
        intro i j a haM u hu hfwd
        have hsdom : (u : ℂ) ∈ (scalar i).domain := by simpa [tests] using hu.1
        have hscalar := scalarControl.real_jet_bound i 0 a haM u hsdom hfwd
        have hscaled : ‖((target i j - b j : ℝ) : ℂ) • realJet a (scalarReference i) u‖ ≤
            K * scalarControl.constant := by
          calc ‖_‖ ≤ ‖((target i j - b j : ℝ) : ℂ)‖ * ‖realJet a (scalarReference i) u‖ := norm_smul_le _ _
            _ ≤ K * scalarControl.constant := mul_le_mul (hdelta i j) hscalar (norm_nonneg _) hK
        rw [hJet]
        by_cases ha0 : a = 0
        · subst a
          simp only [if_pos rfl, zero_add]
          calc ‖(b j : ℂ) + ((target i j - b j : ℝ) : ℂ) • realJet 0 (scalarReference i) u‖ ≤
                ‖(b j : ℂ)‖ + ‖((target i j - b j : ℝ) : ℂ) • realJet 0 (scalarReference i) u‖ := norm_add_le _ _
            _ ≤ ‖b‖ + K * scalarControl.constant := add_le_add (hbcoord j) hscaled
            _ ≤ bound := by dsimp [bound]; linarith [norm_nonneg b]
        · rw [if_neg ha0, zero_add]
          exact hscaled.trans (by dsimp [bound]; linarith [norm_nonneg b])
      positive_jet_small := by
        intro L i j a ha haM u hu hfwd hL
        have hsdom : (u : ℂ) ∈ (scalar i).domain := by simpa [tests] using hu.1
        have hscalar := scalarControl.positive_jet_small L i 0 a ha haM u hsdom hfwd hL
        have hscaled : ‖((target i j - b j : ℝ) : ℂ) • realJet a (scalarReference i) u‖ ≤
            K * (scalarControl.smallJets L).value u := by
          calc ‖_‖ ≤ ‖((target i j - b j : ℝ) : ℂ)‖ * ‖realJet a (scalarReference i) u‖ := norm_smul_le _ _
            _ ≤ K * (scalarControl.smallJets L).value u :=
              mul_le_mul (hdelta i j) hscalar (norm_nonneg _) hK
        rw [hJet, if_neg (Nat.ne_of_gt ha), zero_add]
        simpa [jets] using hscaled
      comparison := by
        intro i sign band j u v hz hfwd
        have hscalar := scalarControl.comparison i sign band 0 u v hz hfwd
        have herr :
            (tests i).value ((u : ℂ) + Complex.I * (v : ℂ)) j -
                realTaylor M (fun w => ((realReference i w j : ℝ) : ℂ)) u v =
              ((target i j - b j : ℝ) : ℂ) *
                ((scalar i).value ((u : ℂ) + Complex.I * (v : ℂ)) 0 -
                  realTaylor M (scalarReference i) u v) := by
          rw [hTaylor]
          simp [tests, profiledOrdinaryValue, smul_eq_mul]
          ring
        rw [herr]
        have hp : 0 ≤ |v| ^ (M + 1) := pow_nonneg (abs_nonneg v) _
        calc
          ‖((target i j - b j : ℝ) : ℂ) *
              ((scalar i).value ((u : ℂ) + Complex.I * (v : ℂ)) 0 -
                realTaylor M (scalarReference i) u v)‖ ≤
            ‖((target i j - b j : ℝ) : ℂ)‖ *
              ‖(scalar i).value ((u : ℂ) + Complex.I * (v : ℂ)) 0 -
                realTaylor M (scalarReference i) u v‖ := norm_mul_le _ _
          _ ≤ K * ‖(scalar i).value ((u : ℂ) + Complex.I * (v : ℂ)) 0 -
                realTaylor M (scalarReference i) u v‖ :=
              mul_le_mul_of_nonneg_right (hdelta i j) (norm_nonneg _)
          _ ≤ K * (scalarControl.constant * |v| ^ (M + 1)) :=
              mul_le_mul_of_nonneg_left hscalar hK
          _ ≤ bound * |v| ^ (M + 1) := by
              calc
                K * (scalarControl.constant * |v| ^ (M + 1)) =
                    (K * scalarControl.constant) * |v| ^ (M + 1) := by ring
                _ ≤ bound * |v| ^ (M + 1) :=
                  mul_le_mul_of_nonneg_right (by
                    dsimp [bound]
                    nlinarith [norm_nonneg b,
                      mul_nonneg hK scalarControl.constant_positive.le]) hp
    }
  }⟩

end Hilbert16.OrdinaryPacketPackages
