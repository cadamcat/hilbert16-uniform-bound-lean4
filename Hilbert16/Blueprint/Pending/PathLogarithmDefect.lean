import Hilbert16.PackageProofs.PathEstimates.Construction.CxBoundary
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.Uniform
import Hilbert16.PackageProofs.PathEstimates.HorizontalPhase
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.Shift
import Hilbert16.PackageProofs.UniformContours.SourceInputs.UniformRows
import Hilbert16.PackageProofs.RetainedContours.Construction.StartRestrictedGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.GoodUnique
import Mathlib.Data.NNReal.Basic
import Hilbert16.Blueprint.Pending.LogarithmDefectIdentity
/-! # Antiholomorphic defect of the triangular logarithms on an angular range -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/- Sketch. Write `∂̄₂ f z := fderiv ℝ f z 1 + I * fderiv ℝ f z I` (twice the
antiholomorphic derivative). Fix `sign`, `j`; downward induction on `i ≥ j`.
At `z` in the range (⊆ `(D sign j).domain` by `determination_domain`, ⊆ `P.domain` by
`path_domain`), `BandDetermination.logarithm_defect_eq` gives `∂̄₂ L_i = 0` for free `i` and
`∂̄₂ L_i = Σ_l c_il exp (L_l) ∂̄₂ L_l + ∂̄₂ β_i` for dependent `i` (`c_il = 0` unless `i < l`,
`F.triangular`); `‖exp L_l‖ = exp (Re L_l)`.
Eventual bounds: `Re L_l ≤ refLog_l + error ≤ refLog_l + 1` (`angular_real`, `j ≤ l`,
`error.tends_zero`); `refLog_l ≤ refLog_j` for `j ≤ l` eventually (`gap_diverges`);
`|z.im| < width / rate_j ≤ 2 width` (`first_bounds`, `positive`); `hdefect` gives
`‖∂̄₂ β_i‖ ≤ c |z.im|`. Hence `‖∂̄₂ L_i‖ ≤ K exp (a refLog_j)` and, as `refLog_j > 1`,
`≤ exp (c refLog_j)` with `c := a + log (1 + K)`; take `U` the maximum of the finitely
many thresholds. Constants: `c, U` depend on `sign, j, i`. -/
/-- Far out on the angular range of band `j`, the antiholomorphic defect of every later
logarithm of that band's determination is at most exponential in the reference logarithm,
when the current backgrounds have defects vanishing on the real ray.
Source: 02-flags.tex:352–364,389–407. -/
theorem PathEstimatesBase.logarithm_defect_eventually {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    (H : PathEstimatesBase P D N width start)
    (hdefect : ∀ sign j l, ∃ c : ℝ, ∀ z, z ∈ angularRange P j width start →
      ‖fderiv ℝ (fun w => (D sign j).background w l) z 1 +
        Complex.I * fderiv ℝ (fun w => (D sign j).background w l) z Complex.I‖ ≤ c * |z.im|)
    (sign : Bool) (j i : Fin m) (hji : j ≤ i) :
    ∃ c U : ℝ, ∀ z, z ∈ angularRange P j width start → U < z.re →
      ‖fderiv ℝ ((D sign j).logarithm i) z 1 +
        Complex.I * fderiv ℝ ((D sign j).logarithm i) z Complex.I‖ ≤
          Real.exp (c * P.referenceLog j z.re) := by
  classical
  -- Downward induction over the nodes of the band, from the last node to `j`.  A node
  -- depends only on later nodes, and the measure below decreases strictly along `>`.
  have key : ∀ n : ℕ, ∀ idx : Fin m, j ≤ idx → m - 1 - idx.val = n →
      ∃ c U : ℝ, ∀ z, z ∈ angularRange P j width start → U < z.re →
        ‖fderiv ℝ ((D sign j).logarithm idx) z 1 +
          Complex.I * fderiv ℝ ((D sign j).logarithm idx) z Complex.I‖ ≤
            Real.exp (c * P.referenceLog j z.re) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro idx hidx hmeasure
      by_cases hfree : idx ∈ Set.range F.freeNode
      · -- Free node: the defect vanishes identically.
        obtain ⟨l, rfl⟩ := hfree
        refine ⟨0, 0, fun z hz _ => ?_⟩
        have h0 := (BandDetermination.logarithm_defect_eq (D sign j)
          (H.determination_domain sign j hz) (H.path_domain j hz)).1 l
        rw [h0]
        simp
      · -- Dependent node: the triangular identity and the later nodes' bounds.
        obtain ⟨cβ₀, hcβ₀⟩ := hdefect sign j idx
        -- The induction hypothesis, available at every strictly later node.
        have hstep : ∀ l : Fin m, idx < l → ∃ c U : ℝ,
            ∀ z, z ∈ angularRange P j width start → U < z.re →
              ‖fderiv ℝ ((D sign j).logarithm l) z 1 +
                Complex.I * fderiv ℝ ((D sign j).logarithm l) z Complex.I‖ ≤
                  Real.exp (c * P.referenceLog j z.re) := by
          intro l hil
          have hlt : m - 1 - l.val < n := by omega
          exact ih (m - 1 - l.val) hlt l (le_trans hidx (le_of_lt hil)) rfl
        -- Bundle the bounds of the later nodes, vacuously for the earlier ones.
        have hex : ∀ l : Fin m, ∃ c U : ℝ, ∀ z, z ∈ angularRange P j width start →
            U < z.re → idx < l →
              ‖fderiv ℝ ((D sign j).logarithm l) z 1 +
                Complex.I * fderiv ℝ ((D sign j).logarithm l) z Complex.I‖ ≤
                  Real.exp (c * P.referenceLog j z.re) := by
          intro l
          by_cases h : idx < l
          · obtain ⟨c, U, hc⟩ := hstep l h
            exact ⟨c, U, fun z hz hzU _ => hc z hz hzU⟩
          · exact ⟨0, 0, fun _ _ _ hlt => absurd hlt h⟩
        let cL : Fin m → ℝ := fun l => (hex l).choose
        let UL : Fin m → ℝ := fun l => (hex l).choose_spec.choose
        have hL : ∀ l : Fin m, ∀ z, z ∈ angularRange P j width start → UL l < z.re →
            idx < l →
              ‖fderiv ℝ ((D sign j).logarithm l) z 1 +
                Complex.I * fderiv ℝ ((D sign j).logarithm l) z Complex.I‖ ≤
                  Real.exp (cL l * P.referenceLog j z.re) :=
          fun l => (hex l).choose_spec.choose_spec
        -- Beyond the threshold, `refLog_l` lies below `refLog_j`.
        have hgap : ∀ l : Fin m, ∃ g : ℝ, ∀ u : ℝ, g ≤ u → idx < l →
            1 ≤ P.referenceLog j u - P.referenceLog l u := by
          intro l
          by_cases h : idx < l
          · have hjl : j < l := lt_of_le_of_lt hidx h
            obtain ⟨g, hg⟩ := Filter.eventually_atTop.1
              ((H.gap_diverges j l hjl).eventually_ge_atTop 1)
            exact ⟨g, fun u hu _ => hg u hu⟩
          · exact ⟨0, fun _ _ hlt => absurd hlt h⟩
        let gL : Fin m → ℝ := fun l => (hgap l).choose
        have hgapL : ∀ l : Fin m, ∀ u : ℝ, gL l ≤ u → idx < l →
            1 ≤ P.referenceLog j u - P.referenceLog l u :=
          fun l => (hgap l).choose_spec
        -- The common vanishing modulus is eventually at most one.
        obtain ⟨uerr, huerr⟩ : ∃ u₀ : ℝ, ∀ u : ℝ, u₀ ≤ u → H.error.value u ≤ 1 := by
          obtain ⟨u₀, hu₀⟩ := Filter.eventually_atTop.1
            ((tendsto_order.1 H.error.tends_zero).2 1 (by norm_num))
          exact ⟨u₀, fun u hu => le_of_lt (hu₀ u hu)⟩
        -- The background defect is bounded by a constant times `|im|`.
        let cβ : ℝ := max cβ₀ 0
        have hcβ : ∀ z, z ∈ angularRange P j width start →
            ‖fderiv ℝ (fun w => (D sign j).background w idx) z 1 +
              Complex.I * fderiv ℝ (fun w => (D sign j).background w idx) z Complex.I‖ ≤
                cβ * |z.im| := by
          intro z hz
          exact le_trans (hcβ₀ z hz)
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg z.im))
        have hcβ_nonneg : 0 ≤ cβ := le_max_right _ _
        -- An exponent dominating every summand.
        let A : ℝ := ∑ l : Fin m, max (2 + cL l) 0
        have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun l _ => le_max_right _ _
        have hA_ge : ∀ l : Fin m, 2 + cL l ≤ A := by
          intro l
          refine le_trans (le_max_left (2 + cL l) 0) ?_
          exact Finset.single_le_sum (f := fun l : Fin m => max (2 + cL l) 0)
            (fun l _ => le_max_right _ _) (Finset.mem_univ l)
        -- The constant of the background defect, and the total coefficient mass.
        let B : ℝ := cβ * (2 * |width|)
        have hB_nonneg : 0 ≤ B :=
          mul_nonneg hcβ_nonneg (mul_nonneg (by norm_num) (abs_nonneg width))
        let K : ℝ := ∑ l : Fin m, |F.coefficient idx l|
        have hK_nonneg : 0 ≤ K := Finset.sum_nonneg fun l _ => abs_nonneg _
        -- One threshold beyond which every eventual estimate is available.
        let U₀ : ℝ := max uerr
          (max (∑ l : Fin m, max (UL l) 0) (∑ l : Fin m, max (gL l) 0))
        have hUL : ∀ l : Fin m, UL l ≤ U₀ := by
          intro l
          have h1 : UL l ≤ max (UL l) 0 := le_max_left _ _
          have h2 : max (UL l) 0 ≤ ∑ k : Fin m, max (UL k) 0 :=
            Finset.single_le_sum (f := fun k : Fin m => max (UL k) 0)
              (fun k _ => le_max_right _ _) (Finset.mem_univ l)
          have h3 : (∑ k : Fin m, max (UL k) 0) ≤ U₀ :=
            le_trans (le_max_left _ _) (le_max_right _ _)
          exact h1.trans (h2.trans h3)
        have hgL : ∀ l : Fin m, gL l ≤ U₀ := by
          intro l
          have h1 : gL l ≤ max (gL l) 0 := le_max_left _ _
          have h2 : max (gL l) 0 ≤ ∑ k : Fin m, max (gL k) 0 :=
            Finset.single_le_sum (f := fun k : Fin m => max (gL k) 0)
              (fun k _ => le_max_right _ _) (Finset.mem_univ l)
          have h3 : (∑ k : Fin m, max (gL k) 0) ≤ U₀ :=
            le_trans (le_max_right _ _) (le_max_right _ _)
          exact h1.trans (h2.trans h3)
        have huerr_le : uerr ≤ U₀ := le_max_left _ _
        refine ⟨A + Real.log (1 + K + B), max start U₀, ?_⟩
        intro z hz hzU
        have hzu : start < z.re := lt_of_le_of_lt (le_max_left _ _) hzU
        have hU₀ : U₀ < z.re := lt_of_le_of_lt (le_max_right _ _) hzU
        have hpos := H.positive j z.re hzu
        have hρ1 : 1 < P.referenceLog j z.re := hpos.1
        have hρpos : 0 < P.referenceLog j z.re := lt_trans zero_lt_one hρ1
        have herr : H.error.value z.re ≤ 1 :=
          huerr z.re (le_of_lt (lt_of_le_of_lt huerr_le hU₀))
        have hrate : 0 < P.rate j z.re := hpos.2
        -- The angular range has positive width, and `|im| ≤ 2 |width|` on it.
        have hwidth_pos : 0 < width := by
          have h3 : 0 < width / P.rate j z.re :=
            lt_of_le_of_lt (abs_nonneg z.im) hz.2
          rw [← div_mul_cancel₀ width hrate.ne']
          exact mul_pos h3 hrate
        have him : |z.im| ≤ 2 * |width| := by
          have hfb := (H.first_bounds j z.re hzu).1
          have hhalf : (1 : ℝ) ≤ 2 * P.rate j z.re := by nlinarith
          have hle : width / P.rate j z.re ≤ 2 * width := by
            rw [div_le_iff₀ hrate]
            nlinarith
          have h2w : |z.im| ≤ 2 * width := le_of_lt (lt_of_lt_of_le hz.2 hle)
          rwa [abs_of_pos hwidth_pos]
        have hbg : ‖fderiv ℝ (fun w => (D sign j).background w idx) z 1 +
            Complex.I * fderiv ℝ (fun w => (D sign j).background w idx) z Complex.I‖ ≤ B := by
          refine le_trans (hcβ z hz) ?_
          exact mul_le_mul_of_nonneg_left him hcβ_nonneg
        -- Each summand is at most `|c_il| exp (A refLog_j)`.
        have hterm : ∀ l : Fin m,
            ‖(F.coefficient idx l : ℂ) * Complex.exp ((D sign j).logarithm l z) *
              (fderiv ℝ ((D sign j).logarithm l) z 1 +
                Complex.I * fderiv ℝ ((D sign j).logarithm l) z Complex.I)‖ ≤
              |F.coefficient idx l| * Real.exp (A * P.referenceLog j z.re) := by
          intro l
          by_cases hil : idx < l
          · have hng : ‖fderiv ℝ ((D sign j).logarithm l) z 1 +
                Complex.I * fderiv ℝ ((D sign j).logarithm l) z Complex.I‖ ≤
                Real.exp (cL l * P.referenceLog j z.re) :=
              hL l z hz (lt_of_le_of_lt (hUL l) hU₀) hil
            have harg : ((D sign j).logarithm l z).re ≤ 2 * P.referenceLog j z.re := by
              have hreal := H.angular_real sign j l z
                (le_of_lt (lt_of_le_of_lt hidx hil)) hz
              have h1 : ((D sign j).logarithm l z).re ≤
                  P.referenceLog l z.re + H.error.value z.re := by
                have := (abs_le.1 hreal).2
                linarith
              have h2 : 1 ≤ P.referenceLog j z.re - P.referenceLog l z.re :=
                hgapL l z.re (le_of_lt (lt_of_le_of_lt (hgL l) hU₀)) hil
              linarith
            have hne : ‖Complex.exp ((D sign j).logarithm l z)‖ ≤
                Real.exp (2 * P.referenceLog j z.re) := by
              rw [Complex.norm_exp]
              exact Real.exp_le_exp.2 harg
            calc ‖(F.coefficient idx l : ℂ) * Complex.exp ((D sign j).logarithm l z) *
                  (fderiv ℝ ((D sign j).logarithm l) z 1 +
                    Complex.I * fderiv ℝ ((D sign j).logarithm l) z Complex.I)‖
                = |F.coefficient idx l| * ‖Complex.exp ((D sign j).logarithm l z)‖ *
                    ‖fderiv ℝ ((D sign j).logarithm l) z 1 +
                      Complex.I * fderiv ℝ ((D sign j).logarithm l) z Complex.I‖ := by
                  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
              _ ≤ |F.coefficient idx l| * Real.exp (2 * P.referenceLog j z.re) *
                    Real.exp (cL l * P.referenceLog j z.re) := by
                  apply mul_le_mul
                  · exact mul_le_mul_of_nonneg_left hne (abs_nonneg _)
                  · exact hng
                  · exact norm_nonneg _
                  · exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
              _ = |F.coefficient idx l| *
                    Real.exp ((2 + cL l) * P.referenceLog j z.re) := by
                  have h : Real.exp (2 * P.referenceLog j z.re) *
                      Real.exp (cL l * P.referenceLog j z.re) =
                      Real.exp ((2 + cL l) * P.referenceLog j z.re) := by
                    rw [← Real.exp_add]
                    congr 1
                    ring
                  rw [mul_assoc, h]
              _ ≤ |F.coefficient idx l| * Real.exp (A * P.referenceLog j z.re) := by
                  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                  exact Real.exp_le_exp.2
                    (mul_le_mul_of_nonneg_right (hA_ge l) hρpos.le)
          · have hcoef : F.coefficient idx l = 0 := F.triangular idx l (not_lt.1 hil)
            simp [hcoef]
        -- Summing the finitely many summands.
        have hsum : ‖∑ l, (F.coefficient idx l : ℂ) *
              Complex.exp ((D sign j).logarithm l z) *
              (fderiv ℝ ((D sign j).logarithm l) z 1 +
                Complex.I * fderiv ℝ ((D sign j).logarithm l) z Complex.I)‖ ≤
              K * Real.exp (A * P.referenceLog j z.re) := by
          calc ‖∑ l, (F.coefficient idx l : ℂ) * Complex.exp ((D sign j).logarithm l z) *
                (fderiv ℝ ((D sign j).logarithm l) z 1 +
                  Complex.I * fderiv ℝ ((D sign j).logarithm l) z Complex.I)‖
              ≤ ∑ l, ‖(F.coefficient idx l : ℂ) * Complex.exp ((D sign j).logarithm l z) *
                  (fderiv ℝ ((D sign j).logarithm l) z 1 +
                    Complex.I * fderiv ℝ ((D sign j).logarithm l) z Complex.I)‖ :=
                norm_sum_le _ _
            _ ≤ ∑ l, |F.coefficient idx l| * Real.exp (A * P.referenceLog j z.re) :=
                Finset.sum_le_sum fun l _ => hterm l
            _ = (∑ l, |F.coefficient idx l|) * Real.exp (A * P.referenceLog j z.re) := by
                simp only [Finset.sum_mul]
        -- The identity of the dependent node, with the two pieces bounded.
        have hdet := (BandDetermination.logarithm_defect_eq (D sign j)
          (H.determination_domain sign j hz) (H.path_domain j hz)).2 idx hfree
        have hmain : ‖fderiv ℝ ((D sign j).logarithm idx) z 1 +
              Complex.I * fderiv ℝ ((D sign j).logarithm idx) z Complex.I‖ ≤
              K * Real.exp (A * P.referenceLog j z.re) + B := by
          rw [hdet]
          exact (norm_add_le _ _).trans (add_le_add hsum hbg)
        -- Absorb the constants into the exponent.
        have hfinal : K * Real.exp (A * P.referenceLog j z.re) + B ≤
            Real.exp ((A + Real.log (1 + K + B)) * P.referenceLog j z.re) := by
          have hexp1 : 1 ≤ Real.exp (A * P.referenceLog j z.re) :=
            Real.one_le_exp (mul_nonneg hA_nonneg hρpos.le)
          have hBexp : B ≤ B * Real.exp (A * P.referenceLog j z.re) := by
            simpa using mul_le_mul_of_nonneg_left hexp1 hB_nonneg
          have hlog : 0 ≤ Real.log (1 + K + B) := Real.log_nonneg (by linarith)
          have hKBe : K + B ≤ Real.exp (Real.log (1 + K + B) * P.referenceLog j z.re) := by
            have h1 : Real.exp (Real.log (1 + K + B)) = 1 + K + B :=
              Real.exp_log (by linarith)
            have h2 : Real.log (1 + K + B) ≤
                Real.log (1 + K + B) * P.referenceLog j z.re := by nlinarith
            calc K + B ≤ 1 + K + B := by linarith
              _ = Real.exp (Real.log (1 + K + B)) := h1.symm
              _ ≤ Real.exp (Real.log (1 + K + B) * P.referenceLog j z.re) :=
                  Real.exp_le_exp.2 h2
          calc K * Real.exp (A * P.referenceLog j z.re) + B
              ≤ K * Real.exp (A * P.referenceLog j z.re) +
                  B * Real.exp (A * P.referenceLog j z.re) := by linarith
            _ = (K + B) * Real.exp (A * P.referenceLog j z.re) := by ring
            _ ≤ Real.exp (Real.log (1 + K + B) * P.referenceLog j z.re) *
                  Real.exp (A * P.referenceLog j z.re) :=
                mul_le_mul_of_nonneg_right hKBe (Real.exp_pos _).le
            _ = Real.exp ((A + Real.log (1 + K + B)) * P.referenceLog j z.re) := by
                rw [← Real.exp_add]
                congr 1
                ring
        exact hmain.trans hfinal
  exact key (m - 1 - i.val) i hji rfl

end Hilbert16.Blueprint
