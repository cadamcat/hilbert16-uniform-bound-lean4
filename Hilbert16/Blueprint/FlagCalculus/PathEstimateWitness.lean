import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.BackgroundSegmentWitness
import Hilbert16.Blueprint.FlagCalculus.Backgrounds
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Pending.ConstantBackgroundDefect
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagPaths.DerivBounds
import Hilbert16.FlagPaths.Estimates
import Hilbert16.FlagPaths.PathEstimates
/-! # A holomorphic one-node path with controlled zero backgrounds -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- A single free node has no dependent triangular equations.
Source: 02-flags.tex:33–49,288–294. -/
def singleFreeSignature : FlagSignature 1 1 where
  freeNode := (OrderIso.refl _).toOrderEmbedding
  coefficient := fun _ _ => 0
  triangular := by intros; rfl
  leading := by intro i hi; exact (hi ⟨i, rfl⟩).elim

/-- The real anchors diverge while all ordinary backgrounds vanish. -/
def singleFreeSequence : FlagSequence singleFreeSignature where
  scale q _ := Real.exp (Real.exp ((q : ℝ) + 3))
  positive := by intros; positivity
  diverges := fun _ => Real.tendsto_exp_atTop.comp
    (Real.tendsto_exp_atTop.comp
      (tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop))
  hierarchy := by intro i j hij; have : i = j := Subsingleton.elim _ _; subst j; exact (lt_irrefl _ hij).elim
  background := fun _ _ => 0
  backgroundLimit := 0
  background_converges := tendsto_const_nhds
  exact_dependency := by intro q i hi; exact (hi ⟨i, rfl⟩).elim

theorem singleFreeSequence_saturated : Saturated singleFreeSequence := by
  constructor
  · intro i j hij
    have : i = j := Subsingleton.elim _ _
    subst j
    exact (lt_irrefl _ hij).elim
  · intro i j hi
    exact (hi ⟨i, rfl⟩).elim

/-- The smallest-node continuation is the entire exponential. -/
def singleFreePath (q : ℕ) : FreePath singleFreeSignature where
  domain := univ
  domain_open := isOpen_univ
  start := (q : ℝ) + 1
  ray := by intros; trivial
  anchor := (q : ℝ) + 3
  anchor_after_start := by linarith
  freeLog z _ := Complex.exp z
  freeLog_analytic := fun z _ => analyticAt_pi_iff.mpr fun _ => analyticAt_cexp
  freeLog_real := by intro u hu i; simp
  referenceBackground := fun _ _ => 0
  referenceBackground_smooth := contDiff_const
  referenceLog := fun _ => Real.exp
  referenceLog_smooth := fun _ => Real.contDiff_exp
  free_agreement := fun _ u _ => (Complex.exp_ofReal_re u).symm
  dependent_agreement := by intro i u hu hi; exact (hi ⟨i, rfl⟩).elim
  smallestNode := 0
  smallest_last := rfl
  smallest_free := ⟨0, rfl⟩
  smallest_log := by intros; rfl
  uncappedAnchor := fun _ => none
  uncapped_positive := by intro i x h; cases h

/-- The explicit path family has a positive fixed backstep. -/
def singleExplicitPaths : ExplicitFlagPaths singleFreeSequence 1 where
  subsequence := id
  strictMono := strictMono_id
  smallest := 0
  smallest_last := rfl
  path := singleFreePath
  backstep := by intro q; dsimp [singleFreePath]; linarith
  anchor_parameter := by intro q; simp [singleFreePath, singleFreeSequence, Real.log_exp]
  anchors_diverge := tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop
  through_anchor := by intro q i; simp [singleFreePath, singleFreeSequence, Real.log_exp]
  background_constant := by intros; rfl
  dependent_uncapped := by intros; rfl
  tuning := fun _ _ => 0
  tuning_zero := fun _ => tendsto_const_nhds
  rules := by
    intro q l
    have hl : l = 0 := Subsingleton.elim _ _
    subst l
    exact Or.inl ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩

def singleBandDetermination (q : ℕ) : BandDetermination (singleFreePath q) where
  domain := univ
  domain_open := isOpen_univ
  background := fun _ _ => 0
  background_smooth := contDiffOn_const
  logarithm := fun _ => Complex.exp
  logarithm_smooth := fun _ => (Complex.contDiff_exp (𝕜 := ℝ)).contDiffOn
  free_identity := by intros; rfl
  dependency_identity := by intro z hz i hi; exact (hi ⟨i, rfl⟩).elim

private theorem realJet_zero (r : ℕ) : realJet r (fun _ : ℝ => (0 : ℂ)) = 0 := by
  ext u
  simp [Hilbert16.FlagPaths.realJet_eq_iteratedDeriv, iteratedDeriv_const]

def zeroControlledBackground (J : ℕ) : ControlledBackground J where
  domain := univ
  domain_open := isOpen_univ
  reference := fun _ => 0
  value := fun _ => 0
  smooth := contDiffOn_const
  reference_smooth := contDiff_const
  constant := 1
  constant_positive := zero_lt_one
  comparison := by
    intro a ha u v hv
    have ht : realTaylor J (fun _ => 0) u = 0 := by
      ext t; simp [realTaylor, realJet_zero]
    rw [ht]
    change ‖realJet a (fun _ : ℝ => (0 : ℂ)) v -
      realJet a (fun _ : ℝ => (0 : ℂ)) v‖ ≤ 1 * |v| ^ (J + 1 - a)
    simpa only [realJet_zero, Pi.zero_apply, sub_self, norm_zero] using
      (show (0 : ℝ) ≤ 1 * |v| ^ (J + 1 - a) by positivity)
  real_jet_bound := by intros; simp [realJet_zero]

/-- Every requested finite order admits the same entire determinations. -/
def singleControlledVariations (J : ℕ) : ControlledPathVariations singleExplicitPaths J where
  path := singleFreePath
  same_free := by intros; rfl
  same_anchor := by intros; rfl
  same_exceptional := by intros; rfl
  backstep := singleExplicitPaths.backstep
  first := 0
  width := 4
  width_large := le_rfl
  constant := 1
  constant_positive := zero_lt_one
  determination := fun q _ _ => singleBandDetermination q
  background := fun _ _ _ _ => zeroControlledBackground J
  path_domain := fun _ _ _ => subset_univ _
  domain := fun _ _ _ _ => subset_univ _
  background_domain := fun _ _ _ _ _ => subset_univ _
  current_background := fun _ _ _ _ _ _ _ => rfl
  real_background := by intros; rfl
  background_bound := by intros; exact le_rfl
  background_defect := fun _ _ _ _ _ => ⟨0, fun z _ => constant_background_defect (c := 0)
    (fun _ => rfl) z⟩

/-- An actual positive-width exponential path satisfies every estimate,
including the vertical logarithmic jets. Its constant-background segment
has a nonempty angular domain. Source: 02-flags.tex:366–407,735–774. -/
theorem singlePathEstimates_nonvacuity (N : ℕ) :
    ∃ q : ℕ, ∃ H : PathEstimates (singleFreePath q)
      (fun _ _ => singleBandDetermination q) N 4 ((q : ℝ) + 2),
      Nonempty (BackgroundSegment (singleFreePath q) N 4 ((q : ℝ) + 2)) ∧
        (angularRange (singleFreePath q) 0 4 ((q : ℝ) + 2)).Nonempty := by
  obtain ⟨U⟩ := Hilbert16.FlagPaths.uniform_estimates
    (V := singleControlledVariations (N + 2)) (S := N + 2) (N := N)
    singleFreeSequence_saturated (by omega) (by omega) le_rfl (by omega)
  let q := U.first
  have H := U.estimate q le_rfl
  change PathEstimates (singleFreePath q) (fun _ _ => singleBandDetermination q) N 4
    ((q : ℝ) + 3 - 1) at H
  have heq : (q : ℝ) + 3 - 1 = (q : ℝ) + 2 := by ring
  rw [heq] at H
  obtain ⟨S, hroom⟩ := BackgroundSegment.constant_reference_nonvacuity H
    (by norm_num) 0 (by intros; rfl)
  exact ⟨q, H, ⟨S⟩, hroom⟩

#print axioms singlePathEstimates_nonvacuity

end Hilbert16.Blueprint
