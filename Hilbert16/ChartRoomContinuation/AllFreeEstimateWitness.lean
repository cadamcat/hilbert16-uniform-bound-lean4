import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Pending.ConstantBackgroundDefect
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.OnPath.PathEstimates
/-! # Path estimates for ordered multiples of one exponential -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Ordered positive exponential logarithms of an entirely free flag have
estimates of every finite order. A saturated sequence with these coefficients
supplies the explicit free paths, with the given anchor on its first member.
Source: `02-flags.tex:288–305,352–407`. -/
theorem exists_allFree_exponential_estimates
    {m k : ℕ} {F : FlagSignature m k} (allFree : ∀ j, j ∈ Set.range F.freeNode)
    (last : Fin m) (lastIndex : last.val + 1 = m)
    (c : Fin m → ℝ) (ordered : StrictAnti c) (large : ∀ j, 1 ≤ c j) (lastCoeff : c last = 1)
    (a : ℝ) (N : ℕ) :
    ∃ (W : FreePath F) (D : BandDetermination W) (S : ℝ),
      Nonempty (PathEstimates W (fun _ _ => D) N 4 S) ∧ W.anchor = a ∧
      (∀ j u, W.referenceLog j u = c j * Real.exp u) ∧
      (∀ l z, W.freeLog z l = (c (F.freeNode l) : ℂ) * Complex.exp z) ∧
      (∀ j z, D.logarithm j z = (c j : ℂ) * Complex.exp z) ∧
      ∀ j (hj : j.val + 1 < m),
        W.uncappedAnchor j = some ((c j - c ⟨j.val + 1, hj⟩) * Real.exp a) := by
  let anchor (q : ℕ) : ℝ := (q : ℝ) + a
  let clock (q : ℕ) : ℝ := Real.exp (anchor q)
  have anchors : Tendsto anchor atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have clocks : Tendsto clock atTop atTop := Real.tendsto_exp_atTop.comp anchors
  have positive (j : Fin m) : 0 < c j := zero_lt_one.trans_le (large j)
  let A : FlagSequence F := {
    scale := fun q j => Real.exp (c j * clock q)
    positive := fun _ _ => Real.exp_pos _
    diverges := fun j => Real.tendsto_exp_atTop.comp (clocks.const_mul_atTop (positive j))
    hierarchy := by
      intro j l hjl
      have gap : 0 < c j - c l := sub_pos.mpr (ordered hjl)
      have decay := Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (clocks.const_mul_atTop gap))
      convert decay using 1
      funext q
      change Real.exp (c l * clock q) / Real.exp (c j * clock q) =
        Real.exp (-((c j - c l) * clock q))
      rw [← Real.exp_sub]
      congr 1
      ring
    background := fun _ => 0
    backgroundLimit := 0
    background_converges := tendsto_const_nhds
    exact_dependency := fun _ j hj => (hj (allFree j)).elim }
  have saturated : Saturated A := by
    have compare (j l : Fin m) : ∀ᶠ q in atTop, A.scale q j ≤ Real.exp (A.scale q l) := by
      have coeffBound : ∀ᶠ x : ℝ in atTop, ‖c j * x ^ 1‖ ≤ 1 * ‖Real.exp x‖ :=
        ((Real.isLittleO_pow_exp_atTop (n := 1)).const_mul_left (c j)).bound one_pos
      filter_upwards [clocks.eventually coeffBound] with q bound
      have first : c j * clock q ≤ Real.exp (clock q) := by
        exact (le_abs_self _).trans (by
          simpa only [pow_one, one_mul, Real.norm_eq_abs, Real.abs_exp] using bound)
      change Real.exp (c j * clock q) ≤ Real.exp (Real.exp (c l * clock q))
      exact Real.exp_le_exp.mpr (first.trans (Real.exp_le_exp.mpr
        (le_mul_of_one_le_left (Real.exp_pos _).le (large l))))
    exact ⟨fun j l _ => Or.inl ⟨⟨1, compare j l⟩, ⟨1, compare l j⟩⟩,
      fun j _ hj _ _ => (hj (allFree j)).elim⟩
  let path (q : ℕ) : FreePath F := {
    domain := univ
    domain_open := isOpen_univ
    start := anchor q - 1
    ray := fun _ _ => mem_univ _
    anchor := anchor q
    anchor_after_start := sub_lt_self _ one_pos
    freeLog := fun z l => (c (F.freeNode l) : ℂ) * Complex.exp z
    freeLog_analytic := fun z _ => analyticAt_pi_iff.mpr fun _ => analyticAt_const.mul analyticAt_cexp
    freeLog_real := fun u _ l => by rw [← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_im]
    referenceBackground := fun _ => 0
    referenceBackground_smooth := contDiff_const
    referenceLog := fun j u => c j * Real.exp u
    referenceLog_smooth := fun _ => contDiff_const.mul Real.contDiff_exp
    free_agreement := fun l u _ => by rw [← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
    dependent_agreement := fun j _ _ hj => (hj (allFree j)).elim
    smallestNode := last
    smallest_last := lastIndex
    smallest_free := allFree last
    smallest_log := fun u _ => by rw [lastCoeff, one_mul]
    uncappedAnchor := fun j => if hj : j.val + 1 < m then some ((c j - c ⟨j.val + 1, hj⟩) * clock q) else none
    uncapped_positive := by
      intro j x hx
      split at hx
      · rename_i next
        rw [← Option.some.inj hx]
        exact mul_pos (sub_pos.mpr (ordered (Fin.lt_def.mpr (Nat.lt_succ_self _)))) (Real.exp_pos _)
      · contradiction }
  let X : ExplicitFlagPaths A 0 := {
    subsequence := id
    strictMono := strictMono_id
    smallest := last
    smallest_last := lastIndex
    path := path
    backstep := fun q => by change anchor q - 1 < anchor q - 0; linarith
    anchor_parameter := fun q => by
      change anchor q = Real.log (Real.log (Real.exp (c last * Real.exp (anchor q))))
      rw [Real.log_exp, lastCoeff, one_mul, Real.log_exp]
    anchors_diverge := anchors
    through_anchor := fun q j => by
      change c j * clock q = Real.log (Real.exp (c j * clock q))
      rw [Real.log_exp]
    background_constant := fun _ _ => rfl
    dependent_uncapped := fun _ j hj => (hj (allFree j)).elim
    tuning := fun _ _ => 0
    tuning_zero := fun _ => tendsto_const_nhds
    rules := by
      intro q l
      let j := F.freeNode l
      by_cases next : j.val + 1 < m
      · let j' : Fin m := ⟨j.val + 1, next⟩
        obtain ⟨l', index⟩ := allFree j'
        refine Or.inr (Or.inl ⟨l', by rw [index], Or.inl ⟨?_, ?_, ?_, ?_⟩⟩)
        · rintro ⟨d, _, owner⟩
          exact owner.2.1.1 (allFree d)
        · change 0 < Real.log (Real.exp (c j * clock q)) - Real.log (Real.exp (c (F.freeNode l') * clock q))
          rw [Real.log_exp, Real.log_exp, index, ← sub_mul]
          exact mul_pos (sub_pos.mpr (ordered (Fin.lt_def.mpr (Nat.lt_succ_self _)))) (Real.exp_pos _)
        · change (if hj : j.val + 1 < m then some ((c j - c ⟨j.val + 1, hj⟩) * clock q) else none) =
            some (Real.log (Real.exp (c j * clock q)) - Real.log (Real.exp (c (F.freeNode l') * clock q)))
          rw [dite_eq_left next, Real.log_exp, Real.log_exp, index, sub_mul]
        · intro z _
          change (c j : ℂ) * Complex.exp z = (c (F.freeNode l') : ℂ) * Complex.exp z +
            ((Real.log (Real.exp (c j * clock q)) - Real.log (Real.exp (c (F.freeNode l') * clock q)) : ℝ) : ℂ) *
              Complex.exp (z - (anchor q : ℂ))
          rw [Real.log_exp, Real.log_exp, ← sub_mul]
          have clockExp : (clock q : ℂ) = Complex.exp (anchor q : ℂ) := Complex.ofReal_exp _
          push_cast
          rw [clockExp, Complex.exp_sub]
          field_simp [Complex.exp_ne_zero (anchor q : ℂ)]
          <;> ring
      · have eq : j = last := Fin.ext (by have := j.isLt; omega)
        refine Or.inl ⟨by rw [show F.freeNode l = last from eq]; exact lastIndex, fun z _ => ?_⟩
        constructor
        · change (c j : ℂ) * Complex.exp z = Complex.exp z
          rw [eq, lastCoeff, Complex.ofReal_one, one_mul]
        · change (if hj : j.val + 1 < m then some ((c j - c ⟨j.val + 1, hj⟩) * clock q) else none) = none
          exact dite_eq_right next }
  let D (q : ℕ) : BandDetermination (path q) := {
    domain := univ
    domain_open := isOpen_univ
    background := fun _ => 0
    background_smooth := contDiffOn_const
    logarithm := fun j z => (c j : ℂ) * Complex.exp z
    logarithm_smooth := fun _ => (contDiff_const.mul (Complex.contDiff_exp (𝕜 := ℝ))).contDiffOn
    free_identity := fun _ _ _ => rfl
    dependency_identity := fun _ _ j hj => (hj (allFree j)).elim }
  obtain ⟨J, _, estimates⟩ := Packages.flag_path_estimates_on_path_proof saturated le_rfl X N
  let V : ControlledPathVariations X J := {
    path := path
    same_free := fun _ => rfl
    same_anchor := fun _ => rfl
    same_exceptional := fun _ => rfl
    backstep := X.backstep
    first := 0
    width := 4
    width_large := le_rfl
    constant := 1
    constant_positive := one_pos
    determination := fun q _ _ => D q
    background := fun _ _ _ _ => zeroControlledBackground J
    path_domain := fun _ _ _ => subset_univ _
    domain := fun _ _ _ _ => subset_univ _
    background_domain := fun _ _ _ _ _ => subset_univ _
    current_background := fun _ _ _ _ _ _ _ => rfl
    real_background := fun _ _ _ _ _ => Complex.ofReal_zero.symm
    background_bound := fun _ _ _ _ => le_rfl
    background_defect := fun _ _ _ _ _ => ⟨0, fun z _ => constant_background_defect (c := 0)
      (fun _ => rfl) z⟩ }
  obtain ⟨S, _, H⟩ := estimates V 0 le_rfl
  refine ⟨path 0, D 0, S, H, by simp [path, anchor], fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  intro j hj
  change (if h : j.val + 1 < m then some ((c j - c ⟨j.val + 1, h⟩) * clock 0) else none) = _
  rw [dite_eq_left hj]
  simp [clock, anchor]

#print axioms exists_allFree_exponential_estimates

end Hilbert16.OneRateLayers.PathSupply
