import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
/-!
# Conjugation symmetry of a field real on real points
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set Metric Filter Asymptotics
open scoped Topology

/-- Coordinatewise conjugation is an isometry of a finite complex product. -/
private theorem norm_conjC {n : ℕ} (w : ComplexSpace n) : ‖conjC w‖ = ‖w‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun i => by
      simpa [conjC] using norm_le_pi_norm w i
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg (conjC w))).2 fun i => by
      simpa [conjC] using norm_le_pi_norm (conjC w) i

private theorem conjC_update {n : ℕ} (w : ComplexSpace n) (i : Fin n) (z : ℂ) :
    conjC (Function.update w i z) = Function.update (conjC w) i (star z) := by
  funext j
  by_cases hji : j = i
  · subst j
    simp [conjC, Function.update_self]
  · simp [conjC, Function.update_of_ne hji]

private theorem analyticOnNhd_star_comp_star {f : ℂ → ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hf : AnalyticOnNhd ℂ f D) :
    AnalyticOnNhd ℂ (fun z => star (f (star z))) (star ⁻¹' D) := by
  have hdiff : DifferentiableOn ℂ (fun z => star (f (star z))) (star ⁻¹' D) := by
    intro z hz
    have hderiv := (hf (star z) hz).differentiableAt.hasDerivAt
    have hnew : HasDerivAt (fun z => star (f (star z)))
        (star (deriv f (star z))) z := by
      rw [hasDerivAt_iff_isLittleO_nhds_zero] at hderiv ⊢
      have hstar : Filter.Tendsto (star : ℂ → ℂ) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_star.continuousAt (x := (0 : ℂ))).tendsto
      have hcomp := hderiv.comp_tendsto hstar
      refine IsLittleO.of_norm_norm ?_
      have hnorm := hcomp.norm_norm
      refine (hnorm.congr' ?_ ?_)
      · filter_upwards with u
        simp only [Function.comp_apply]
        have harg : star (z + u) = star z + star u := by simp
        rw [harg]
        have hrem : star (f (star z + star u) - f (star z) -
            (star u) • deriv f (star z)) =
            star (f (star z + star u)) - star (f (star z)) -
              u • star (deriv f (star z)) := by
          simp [map_sub, map_smul]
        rw [← hrem, norm_star]
      · filter_upwards with u
        simp [norm_star]
    exact hnew.differentiableAt.differentiableWithinAt
  exact hdiff.analyticOnNhd (hD.preimage continuous_star)

private theorem polyC_conjC_mem {k r : ℕ} {ω₀ : Space k} {ζ₀ ρ : ℝ}
    {w : ComplexSpace (k + r + 1)}
    (hw : w ∈ polyC (k := k) (r := r) (complexify ω₀) ζ₀ ρ) :
    conjC w ∈ polyC (k := k) (r := r) (complexify ω₀) ζ₀ ρ := by
  rcases hw with ⟨hOrd, hProf, hState⟩
  refine ⟨?_, ?_, ?_⟩
  · have heq : argOrdC (conjC w) - complexify ω₀ = conjC (argOrdC w - complexify ω₀) := by
      funext i; simp [argOrdC, conjC, complexify]
    rw [heq, norm_conjC]
    exact hOrd
  · have heq : argProfC (conjC w) = conjC (argProfC w) := by
      funext i; simp [argProfC, conjC]
    rw [heq, norm_conjC]
    simpa using hProf
  · have heq : (conjC w) (Fin.last _) - (ζ₀ : ℂ) = star (w (Fin.last _) - (ζ₀ : ℂ)) := by
      simp [conjC]
    rw [heq, norm_star]
    exact hState

/-- Replacing one complex coordinate by its real part can only shrink any
coordinate block measured from a real center. -/
private theorem norm_project_update_re_le {m n : ℕ} (w : Fin n → ℂ) (i : Fin n)
    (f : Fin m → Fin n) (c : Fin m → ℝ) :
    ‖fun j => Function.update w i (w i).re (f j) - (c j : ℂ)‖ ≤
      ‖fun j => w (f j) - (c j : ℂ)‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro j
  by_cases hj : f j = i
  · rw [hj]
    simp only [Function.update_self]
    have hle : ‖((w i).re : ℂ) - (c j : ℂ)‖ ≤ ‖w i - (c j : ℂ)‖ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact Complex.abs_re_le_norm (w i - (c j : ℂ))
    calc
      ‖((w i).re : ℂ) - (c j : ℂ)‖ ≤ ‖w i - (c j : ℂ)‖ := hle
      _ ≤ ‖fun j => w (f j) - (c j : ℂ)‖ := by
        simpa only [hj] using
          (norm_le_pi_norm (fun j => w (f j) - (c j : ℂ)) j)
  · simpa [Function.update_of_ne hj] using norm_le_pi_norm
      (fun j => w (f j) - (c j : ℂ)) j

private theorem polyC_update_re_mem {k r : ℕ} {ω₀ : Space k} {ζ₀ ρ : ℝ}
    {w : ComplexSpace (k + r + 1)}
    (hw : w ∈ polyC (k := k) (r := r) (complexify ω₀) ζ₀ ρ)
    (i : Fin (k + r + 1)) :
    Function.update w i (w i).re ∈ polyC (k := k) (r := r) (complexify ω₀) ζ₀ ρ := by
  rcases hw with ⟨hOrd, hProf, hState⟩
  refine ⟨?_, ?_, ?_⟩
  · have hle := norm_project_update_re_le w i
      (fun j => Fin.castAdd 1 (Fin.castAdd r j)) ω₀
    have hle' : ‖argOrdC (Function.update w i (w i).re) - complexify ω₀‖ ≤
        ‖argOrdC w - complexify ω₀‖ := by
      change ‖fun j => Function.update w i (w i).re
          (Fin.castAdd 1 (Fin.castAdd r j)) - (ω₀ j : ℂ)‖ ≤
        ‖fun j => w (Fin.castAdd 1 (Fin.castAdd r j)) - (ω₀ j : ℂ)‖
      exact hle
    exact lt_of_le_of_lt hle' hOrd
  · have hle := norm_project_update_re_le w i
      (fun j => Fin.castAdd 1 (Fin.natAdd k j)) (fun _ => 0)
    have hle' : ‖argProfC (Function.update w i (w i).re)‖ ≤ ‖argProfC w‖ := by
      change ‖fun j => Function.update w i (w i).re
          (Fin.castAdd 1 (Fin.natAdd k j))‖ ≤
        ‖fun j => w (Fin.castAdd 1 (Fin.natAdd k j))‖
      simpa using hle
    exact lt_of_le_of_lt hle' hProf
  · by_cases hi : i = Fin.last (k + r)
    · subst i
      have hle : ‖((w (Fin.last (k + r))).re : ℂ) - (ζ₀ : ℂ)‖ ≤
          ‖w (Fin.last (k + r)) - (ζ₀ : ℂ)‖ := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact Complex.abs_re_le_norm (w (Fin.last (k + r)) - (ζ₀ : ℂ))
      simpa only [Function.update_self] using lt_of_le_of_lt hle hState
    · have hne : Fin.last (k + r) ≠ i := fun heq => hi heq.symm
      simpa [Function.update_of_ne hne] using hState

private theorem polyC_convex {k r : ℕ} (ω₀ : Space k) (ζ₀ ρ : ℝ) :
    Convex ℝ (polyC (k := k) (r := r) (complexify ω₀) ζ₀ ρ) := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hxOrd, hxProf, hxState⟩
  rcases hy with ⟨hyOrd, hyProf, hyState⟩
  have hρ : 0 < ρ := lt_of_le_of_lt (norm_nonneg _) hxOrd
  have hOrd : argOrdC (a • x + b • y) - complexify ω₀ =
      a • (argOrdC x - complexify ω₀) + b • (argOrdC y - complexify ω₀) := by
    funext i
    change (a • x (Fin.castAdd 1 (Fin.castAdd r i)) +
        b • y (Fin.castAdd 1 (Fin.castAdd r i))) - (ω₀ i : ℂ) =
      a • (x (Fin.castAdd 1 (Fin.castAdd r i)) - (ω₀ i : ℂ)) +
        b • (y (Fin.castAdd 1 (Fin.castAdd r i)) - (ω₀ i : ℂ))
    calc
      _ = a • x (Fin.castAdd 1 (Fin.castAdd r i)) +
          b • y (Fin.castAdd 1 (Fin.castAdd r i)) -
          (a + b) • (ω₀ i : ℂ) := by rw [hab]; simp
      _ = _ := by module
  have hProf : argProfC (a • x + b • y) =
      a • argProfC x + b • argProfC y := by
    funext i
    simp [argProfC, Pi.add_apply, Pi.smul_apply]
  have hState : (a • x + b • y) (Fin.last (k + r)) - (ζ₀ : ℂ) =
      a • (x (Fin.last (k + r)) - (ζ₀ : ℂ)) +
        b • (y (Fin.last (k + r)) - (ζ₀ : ℂ)) := by
    simp only [Pi.add_apply, Pi.smul_apply]
    calc
      _ = a • x (Fin.last (k + r)) + b • y (Fin.last (k + r)) -
          (a + b) • (ζ₀ : ℂ) := by rw [hab]; simp
      _ = _ := by module
  refine ⟨?_, ?_, ?_⟩
  · rw [hOrd]
    calc
      ‖a • (argOrdC x - complexify ω₀) + b • (argOrdC y - complexify ω₀)‖
          ≤ a * ‖argOrdC x - complexify ω₀‖ + b * ‖argOrdC y - complexify ω₀‖ := by
            calc
              _ ≤ ‖a • (argOrdC x - complexify ω₀)‖ +
                  ‖b • (argOrdC y - complexify ω₀)‖ := norm_add_le _ _
              _ = _ := by simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha,
                abs_of_nonneg hb]
      _ < a * ρ + b * ρ := by
        by_cases ha0 : a = 0
        · have hb1 : b = 1 := by nlinarith [hab]
          rw [ha0, hb1]
          simpa using hyOrd
        · have haPos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have h1 := mul_lt_mul_of_pos_left hxOrd haPos
          have h2 := mul_le_mul_of_nonneg_left hyOrd.le hb
          exact add_lt_add_of_lt_of_le h1 h2
      _ = ρ := by nlinarith
  · rw [hProf]
    calc
      ‖a • argProfC x + b • argProfC y‖
          ≤ a * ‖argProfC x‖ + b * ‖argProfC y‖ := by
            calc
              _ ≤ ‖a • argProfC x‖ + ‖b • argProfC y‖ := norm_add_le _ _
              _ = _ := by simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha,
                abs_of_nonneg hb]
      _ < a * ρ + b * ρ := by
        by_cases ha0 : a = 0
        · have hb1 : b = 1 := by nlinarith [hab]
          rw [ha0, hb1]
          simpa using hyProf
        · have haPos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have h1 := mul_lt_mul_of_pos_left hxProf haPos
          have h2 := mul_le_mul_of_nonneg_left hyProf.le hb
          exact add_lt_add_of_lt_of_le h1 h2
      _ = ρ := by nlinarith
  · rw [hState]
    calc
      ‖a • (x (Fin.last (k + r)) - (ζ₀ : ℂ)) +
          b • (y (Fin.last (k + r)) - (ζ₀ : ℂ))‖
          ≤ a * ‖x (Fin.last (k + r)) - (ζ₀ : ℂ)‖ +
            b * ‖y (Fin.last (k + r)) - (ζ₀ : ℂ)‖ := by
            calc
              _ ≤ ‖a • (x (Fin.last (k + r)) - (ζ₀ : ℂ))‖ +
                  ‖b • (y (Fin.last (k + r)) - (ζ₀ : ℂ))‖ := norm_add_le _ _
              _ = _ := by simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha,
                abs_of_nonneg hb]
      _ < a * ρ + b * ρ := by
        by_cases ha0 : a = 0
        · have hb1 : b = 1 := by nlinarith [hab]
          rw [ha0, hb1]
          simpa using hyState
        · have haPos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have h1 := mul_lt_mul_of_pos_left hxState haPos
          have h2 := mul_le_mul_of_nonneg_left hyState.le hb
          exact add_lt_add_of_lt_of_le h1 h2
      _ = ρ := by nlinarith

private theorem polyC_isOpen {k r : ℕ} (ω₀ : Space k) (ζ₀ ρ : ℝ) :
    IsOpen (polyC (k := k) (r := r) (complexify ω₀) ζ₀ ρ) := by
  have hOrd : Continuous (argOrdC : ComplexSpace (k + r + 1) → ComplexSpace k) :=
    continuous_pi fun i => continuous_apply (Fin.castAdd 1 (Fin.castAdd r i))
  have hProf : Continuous (argProfC : ComplexSpace (k + r + 1) → ComplexSpace r) :=
    continuous_pi fun j => continuous_apply (Fin.castAdd 1 (Fin.natAdd k j))
  exact (isOpen_lt (continuous_norm.comp (hOrd.sub continuous_const)) continuous_const).inter
    ((isOpen_lt (continuous_norm.comp hProf) continuous_const).inter
      (isOpen_lt (continuous_norm.comp ((continuous_apply (Fin.last (k + r))).sub continuous_const))
        continuous_const))

private theorem sliceMap_analyticOnNhd {n : ℕ} (w : ComplexSpace n) (i : Fin n) :
    AnalyticOnNhd ℂ (fun z : ℂ => Function.update w i z) Set.univ := by
  apply AnalyticOnNhd.pi
  intro j
  by_cases hji : j = i
  · subst j
    simpa [Function.update_self] using (analyticOnNhd_id :
      AnalyticOnNhd ℂ (fun z : ℂ => z) Set.univ)
  · simpa [Function.update_of_ne hji] using (analyticOnNhd_const :
      AnalyticOnNhd ℂ (fun _ : ℂ => w j) Set.univ)

private theorem continuous_sliceMap {n : ℕ} (w : ComplexSpace n) (i : Fin n) :
    Continuous (fun z : ℂ => Function.update w i z) := by
  apply continuous_pi
  intro j
  by_cases hji : j = i
  · subst j
    exact continuous_id.congr (fun z => by simp [Function.update_self])
  · simpa [Function.update_of_ne hji] using (continuous_const : Continuous fun _ : ℂ => w j)

/-
Proof sketch:
`polyC (complexify ω₀) ζ₀ ρ` is the sup-norm ball of radius `ρ` around the real point
`mkArgC (complexify ω₀) 0 ζ₀`, hence `conjC`-invariant. `H(w) := star (E.value (conjC w)) - E.value w`
is complex analytic on it (conjugation on both sides: `HasFDerivAt` of `star ∘ f ∘ conjC` is the
conjugated derivative; or via `DifferentiableAt.conj_conj` coordinatewise) and vanishes at real
points (`E.real_values`). Show `H = 0` on the ball by induction over coordinates: if `H` vanishes
whenever the coordinates `≥ i` are real, fix all coordinates but the `i`-th; the one-variable slice
is analytic on a disc (convex), vanishes on its real diameter (accumulation point), hence vanishes
on the disc (`AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero`).
-/
/-- A bounded holomorphic field real on real points of a polydisc around a
real point is conjugation symmetric there. -/
theorem conj_symm_polyC {k r : ℕ} (E : BoundedAnalyticField (k + r + 1)) (ω₀ : Space k) (ζ₀ : ℝ)
    {ρ : ℝ} (h : polyC (complexify ω₀) (ζ₀ : ℂ) ρ ⊆ E.domain) :
    ∀ w ∈ polyC (complexify ω₀) (ζ₀ : ℂ) ρ, E.value (conjC w) = star (E.value w) := by
  let P := polyC (k := k) (r := r) (complexify ω₀) (ζ₀ : ℂ) ρ
  let H : ComplexSpace (k + r + 1) → ℂ := fun w => star (E.value (conjC w)) - E.value w
  have hPopen : IsOpen P := by
    simpa [P] using polyC_isOpen (k := k) (r := r) ω₀ ζ₀ ρ
  have hPconv : Convex ℝ P := by
    simpa [P] using polyC_convex (k := k) (r := r) ω₀ ζ₀ ρ
  have hQ : ∀ m : ℕ, m ≤ k + r + 1 → ∀ w ∈ P,
      (∀ i, m ≤ i.val → (w i).im = 0) → H w = 0 := by
    intro m
    induction m with
    | zero =>
        intro hm w hw hreal
        have hcast : complexify (fun i => (w i).re) = w := by
          funext i
          apply Complex.ext
          · simp [complexify]
          · simp [complexify, hreal i (by omega)]
        have hxP : complexify (fun i => (w i).re) ∈ P := by
          rw [hcast]
          exact hw
        have hre0 := E.real_values (fun i => (w i).re) (h hxP)
        have hre : (E.value w).im = 0 := by
          rw [← hcast]
          exact hre0
        have hstar : star (E.value w) = E.value w := by
          apply Complex.ext
          · simp
          · simp [Complex.star_def, hre]
        have hc : conjC w = w := by
          funext i
          apply Complex.ext
          · simp [conjC]
          · simp [conjC, hreal i (by omega)]
        change star (E.value (conjC w)) - E.value w = 0
        rw [hc, hstar]
        simp
    | succ m ih =>
        intro hm w hw hreal
        have hm_lt : m < k + r + 1 := Nat.lt_of_succ_le hm
        let i : Fin (k + r + 1) := ⟨m, hm_lt⟩
        let S : Set ℂ := {z | Function.update w i z ∈ P}
        have hcenter : ((w i).re : ℂ) ∈ S := by
          change Function.update w i ((w i).re : ℂ) ∈ P
          exact polyC_update_re_mem (by simpa [P] using hw) i
        have htarget : w i ∈ S := by
          change Function.update w i (w i) ∈ P
          have hupdate : Function.update w i (w i) = w := by
            funext j
            by_cases hji : j = i
            · subst j
              simp [Function.update_self]
            · simp [Function.update_of_ne hji]
          rw [hupdate]
          exact hw
        have hSopen : IsOpen S := by
          dsimp [S]
          exact hPopen.preimage (continuous_sliceMap w i)
        have hSconv : Convex ℝ S := by
          intro z hz z' hz' a b ha hb hab
          have hzP : Function.update w i z ∈ P := by simpa [S] using hz
          have hz'P : Function.update w i z' ∈ P := by simpa [S] using hz'
          have hmem : a • Function.update w i z + b • Function.update w i z' ∈ P :=
            hPconv hzP hz'P ha hb hab
          have heq : Function.update w i (a • z + b • z') =
              a • Function.update w i z + b • Function.update w i z' := by
            funext j
            by_cases hji : j = i
            · subst j
              simp only [Function.update_self, Pi.add_apply, Pi.smul_apply]
            · simp only [Function.update_of_ne hji, Pi.add_apply, Pi.smul_apply]
              calc
                w j = (a + b) • w j := by rw [hab]; simp
                _ = a • w j + b • w j := by rw [add_smul]
          change Function.update w i (a • z + b • z') ∈ P
          rw [heq]
          exact hmem
        let φ : ℂ → ℂ := fun z => H (Function.update w i z)
        have hφ : AnalyticOnNhd ℂ φ S := by
          have hslice : AnalyticOnNhd ℂ (fun z : ℂ => Function.update w i z) S :=
            (sliceMap_analyticOnNhd w i).mono (Set.subset_univ _)
          have hmap : Set.MapsTo (fun z : ℂ => Function.update w i z) S E.domain :=
            fun _ hz => h (by simpa [S] using hz)
          have hfirst : AnalyticOnNhd ℂ (fun z : ℂ => E.value (Function.update w i z)) S :=
            E.analytic.comp hslice hmap
          let D : Set ℂ := {z | Function.update (conjC w) i z ∈ E.domain}
          have hDopen : IsOpen D := by
            dsimp [D]
            exact E.domain_open.preimage (continuous_sliceMap (conjC w) i)
          have hDanalytic : AnalyticOnNhd ℂ
              (fun z : ℂ => E.value (Function.update (conjC w) i z)) D := by
            have hs : AnalyticOnNhd ℂ
                (fun z : ℂ => Function.update (conjC w) i z) D :=
              (sliceMap_analyticOnNhd (conjC w) i).mono (Set.subset_univ D)
            have hm : Set.MapsTo (fun z : ℂ => Function.update (conjC w) i z) D E.domain :=
              fun _ hz => hz
            exact E.analytic.comp hs hm
          have hstar : AnalyticOnNhd ℂ
              (fun z : ℂ => star (E.value (Function.update (conjC w) i (star z))))
              (star ⁻¹' D) := analyticOnNhd_star_comp_star hDopen hDanalytic
          have hstarMap : Set.MapsTo (fun z : ℂ => z) S (star ⁻¹' D) := by
            intro z hz
            change Function.update (conjC w) i (star z) ∈ E.domain
            rw [← conjC_update w i z]
            exact h (polyC_conjC_mem (by simpa [S] using hz))
          have hstar' : AnalyticOnNhd ℂ
              (fun z : ℂ => star (E.value (Function.update (conjC w) i (star z)))) S :=
            hstar.mono hstarMap
          have hpoint : S.EqOn
              ((fun z : ℂ => star (E.value (Function.update (conjC w) i (star z)))) -
                (fun z => E.value (Function.update w i z)))
              (fun z => star (E.value (conjC (Function.update w i z))) -
                E.value (Function.update w i z)) := by
            intro z hz
            simp [conjC_update]
          change AnalyticOnNhd ℂ
            (fun z => star (E.value (conjC (Function.update w i z))) -
              E.value (Function.update w i z)) S
          exact (hstar'.sub hfirst).congr hSopen hpoint
        have hzeroReal : ∀ z : ℂ, z ∈ S → z.im = 0 → φ z = 0 := by
          intro z hz hzim
          have hvec : ∀ j, m ≤ j.val → (Function.update w i z j).im = 0 := by
            intro j hj
            by_cases hji : j = i
            · subst j
              simp [Function.update_self, hzim]
            · have hjlt : m < j.val := by
                have hne : j.val ≠ m := fun hval => hji (Fin.ext hval)
                omega
              have hjreal := hreal j (by omega)
              simpa [Function.update_of_ne hji] using hjreal
          have hz0 := ih (Nat.le_of_lt hm_lt) (Function.update w i z) (by simpa [S] using hz) hvec
          simpa [φ] using hz0
        have hfreq : ∃ᶠ z in 𝓝[≠] ((w i).re : ℂ), φ z = 0 := by
          apply Filter.frequently_iff.mpr
          intro U hU
          rcases Metric.mem_nhdsWithin_iff.mp hU with ⟨ε, hε, hsub⟩
          rcases Metric.mem_nhds_iff.mp (hSopen.mem_nhds hcenter) with ⟨δ, hδ, hball⟩
          let t : ℝ := min ε δ / 2
          have htpos : 0 < t := by dsimp [t]; positivity
          have htε : t < ε := by
            dsimp [t]
            have hmin := min_le_left ε δ
            nlinarith [hε]
          have htδ : t < δ := by
            dsimp [t]
            have hmin := min_le_right ε δ
            nlinarith [hδ]
          let z : ℂ := (((w i).re + t : ℝ) : ℂ)
          have hzdist : dist z ((w i).re : ℂ) = t := by
            rw [dist_eq_norm]
            simp [z, Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg htpos.le]
          have hzne : z ≠ ((w i).re : ℂ) := by
            intro heq
            have hdistne : dist z ((w i).re : ℂ) ≠ 0 := by rw [hzdist]; exact ne_of_gt htpos
            exact hdistne (by simpa [heq])
          have hzS : z ∈ S := hball (by simpa [Metric.mem_ball, hzdist] using htδ)
          have hzU : z ∈ U := hsub ⟨by simpa [Metric.mem_ball, hzdist] using htε, hzne⟩
          have hzim : z.im = 0 := by simp [z]
          exact ⟨z, hzU, hzeroReal z hzS hzim⟩
        have hvanish := hφ.eqOn_zero_of_preconnected_of_frequently_eq_zero
          hSconv.isPreconnected hcenter hfreq
        have hgoal := hvanish htarget
        simpa [φ, H] using hgoal
  intro w hw
  have hzero := hQ (k + r + 1) le_rfl w (by simpa [P] using hw) (by
    intro i hi
    omega)
  have hconjEq : star (E.value (conjC w)) = E.value w := by
    change star (E.value (conjC w)) - E.value w = 0 at hzero
    exact sub_eq_zero.mp hzero
  simpa using congrArg star hconjEq

end Hilbert16.BoxKernels
