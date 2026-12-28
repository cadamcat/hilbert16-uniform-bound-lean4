import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Basic
import Hilbert16.BoxKernels.SimpleNonzero.FormProof.Data
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
/-!
# Additive action step: `rateEuler_shift_eq`
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.AdditivePrimitives Set Metric

/-
Proof sketch:
`rateEuler rt F w = Σ_j rt_j X_j coordDeriv_j F w` with `coordDeriv_j F w = fderiv ℂ F w e_j`
(`e_j = Pi.single (profile slot j) 1`). Both sides of `heq` agree on the open set `U ∋ w`, so their
`fderiv` at `w` agree (`Filter.EventuallyEq.fderiv_eq`). Differentiate the right side: product rule;
`fun w => pot (zeroProfC w)` has zero derivative along `e_j` (`zeroProfC (w + t e_j) = zeroProfC w`,
so the composition is constant on that line; it is differentiable at `w` since `zeroProfC` is
continuous linear and `zeroProfC w ∈ U`); `shift w ∈ slitPlane` (`‖shift w - 1‖ ≤ 1/2`), so
`HasFDerivAt.cpow_const` gives `λ h^{λ-1} dh` and `HasFDerivAt.clog` gives `dh / h`. Sum over `j`
with weights `rt_j X_j` (`Finset.sum_add_distrib`, `Finset.mul_sum`).
-/
theorem zeroProfC_add {k r : ℕ} (x y : ComplexSpace (k + r + 1)) :
    zeroProfC (x + y) = zeroProfC x + zeroProfC y := by
  ext i
  refine Fin.addCases ?_ ?_ i
  · intro i₁
    refine Fin.addCases ?_ ?_ i₁
    · intro i₂
      simp [zeroProfC, mkArgC, argOrdC, Fin.append_left]
    · intro i₂
      simp [zeroProfC, mkArgC, Fin.append_left, Fin.append_right]
  · intro i₁
    simp [zeroProfC, mkArgC, Fin.append_right]

theorem zeroProfC_smul {k r : ℕ} (c : ℂ) (x : ComplexSpace (k + r + 1)) :
    zeroProfC (c • x) = c • zeroProfC x := by
  ext i
  refine Fin.addCases ?_ ?_ i
  · intro i₁
    refine Fin.addCases ?_ ?_ i₁
    · intro i₂
      simp [zeroProfC, mkArgC, argOrdC, Fin.append_left]
    · intro i₂
      simp [zeroProfC, mkArgC, Fin.append_left, Fin.append_right]
  · intro i₁
    simp [zeroProfC, mkArgC, Fin.append_right]

def zeroProfLM (k r : ℕ) : ComplexSpace (k + r + 1) →ₗ[ℂ] ComplexSpace (k + r + 1) where
  toFun := zeroProfC
  map_add' := zeroProfC_add
  map_smul' := zeroProfC_smul

def zeroProfCLM (k r : ℕ) : ComplexSpace (k + r + 1) →L[ℂ] ComplexSpace (k + r + 1) :=
  LinearMap.toContinuousLinearMap (zeroProfLM k r)

theorem hasFDerivAt_zeroProfC {k r : ℕ} (x : ComplexSpace (k + r + 1)) :
    HasFDerivAt zeroProfC (zeroProfCLM k r) x :=
  (zeroProfCLM k r).hasFDerivAt

theorem zeroProfC_zero {k r : ℕ} : zeroProfC (0 : ComplexSpace (k + r + 1)) = 0 := by
  ext i
  refine Fin.addCases ?_ ?_ i
  · intro i₁
    refine Fin.addCases ?_ ?_ i₁
    · intro i₂
      simp [zeroProfC, mkArgC, argOrdC, Fin.append_left]
    · intro i₂
      simp [zeroProfC, mkArgC, Fin.append_left, Fin.append_right]
  · intro i₁
    simp [zeroProfC, mkArgC, Fin.append_right]

theorem zeroProfC_single_prof {k r : ℕ} (j : Fin r) :
    zeroProfC (Pi.single (Fin.castAdd 1 (Fin.natAdd k j)) (1 : ℂ) : ComplexSpace (k + r + 1)) = 0 := by
  let e : ComplexSpace (k + r + 1) := Pi.single (Fin.castAdd 1 (Fin.natAdd k j)) (1 : ℂ)
  have hord : argOrdC e = (0 : ComplexSpace k) := by
    ext i
    dsimp [argOrdC, e]
    rw [Pi.single_apply]
    have hne : Fin.castAdd 1 (Fin.natAdd k j) ≠ Fin.castAdd 1 (Fin.castAdd r i) := by
      intro h
      have hval := congr_arg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      have := i.isLt
      omega
    split_ifs with h
    · exact (hne h.symm).elim
    · rfl
  have hlast : e (Fin.last (k + r)) = 0 := by
    dsimp [e]
    rw [Pi.single_apply]
    have hne : Fin.castAdd 1 (Fin.natAdd k j) ≠ Fin.last (k + r) := by
      intro h
      have hval := congr_arg Fin.val h
      simp only [Fin.val_last, Fin.val_castAdd, Fin.val_natAdd] at hval
      have := j.isLt
      omega
    split_ifs with h
    · exact (hne h.symm).elim
    · rfl
  change mkArgC (argOrdC e) 0 (e (Fin.last (k + r))) = 0
  rw [hord, hlast]
  exact zeroProfC_zero

theorem coordDeriv_comp_zeroProfC {k r : ℕ} {F : ComplexSpace (k + r + 1) → ℂ}
    {w : ComplexSpace (k + r + 1)} (hF : DifferentiableAt ℂ F (zeroProfC w)) (j : Fin r) :
    coordDeriv (Fin.castAdd 1 (Fin.natAdd k j)) (fun v => F (zeroProfC v)) w = 0 := by
  unfold coordDeriv
  have hdiff : HasFDerivAt (fun v => F (zeroProfC v))
      ((fderiv ℂ F (zeroProfC w)).comp (zeroProfCLM k r)) w :=
    hF.hasFDerivAt.comp w (hasFDerivAt_zeroProfC w)
  rw [hdiff.fderiv]
  change (fderiv ℂ F (zeroProfC w)) ((zeroProfCLM k r) (Pi.single (Fin.castAdd 1 (Fin.natAdd k j)) 1)) = 0
  have hz : (zeroProfCLM k r) (Pi.single (Fin.castAdd 1 (Fin.natAdd k j)) 1) = 0 := by
    change zeroProfC (Pi.single (Fin.castAdd 1 (Fin.natAdd k j)) 1) = 0
    exact zeroProfC_single_prof j
  rw [hz, map_zero]

theorem rateEuler_comp_zeroProfC {k r : ℕ} (rt : Fin r → ℚ) {F : ComplexSpace (k + r + 1) → ℂ}
    {w : ComplexSpace (k + r + 1)} (hF : DifferentiableAt ℂ F (zeroProfC w)) :
    rateEuler rt (fun v => F (zeroProfC v)) w = 0 := by
  unfold rateEuler
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [coordDeriv_comp_zeroProfC hF j, mul_zero]

theorem mem_slitPlane_of_near {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 2) : z ∈ Complex.slitPlane :=
  Complex.ball_one_subset_slitPlane (by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hz.trans_lt (by norm_num))

theorem coordDeriv_add {n : ℕ} {f g : ComplexSpace n → ℂ} {w : ComplexSpace n}
    (hf : DifferentiableAt ℂ f w) (hg : DifferentiableAt ℂ g w) (i : Fin n) :
    coordDeriv i (fun v => f v + g v) w = coordDeriv i f w + coordDeriv i g w := by
  unfold coordDeriv
  change (fderiv ℂ (f + g) w) (Pi.single i 1) =
    (fderiv ℂ f w) (Pi.single i 1) + (fderiv ℂ g w) (Pi.single i 1)
  rw [fderiv_add hf hg]
  rfl

theorem coordDeriv_mul {n : ℕ} {f g : ComplexSpace n → ℂ} {w : ComplexSpace n}
    (hf : DifferentiableAt ℂ f w) (hg : DifferentiableAt ℂ g w) (i : Fin n) :
    coordDeriv i (fun v => f v * g v) w =
      f w * coordDeriv i g w + g w * coordDeriv i f w := by
  unfold coordDeriv
  change (fderiv ℂ (f * g) w) (Pi.single i 1) =
    f w * (fderiv ℂ g w) (Pi.single i 1) + g w * (fderiv ℂ f w) (Pi.single i 1)
  rw [fderiv_mul hf hg]
  simp [smul_eq_mul]

theorem coordDeriv_cpow_const {n : ℕ} {f : ComplexSpace n → ℂ} {w : ComplexSpace n}
    (hf : DifferentiableAt ℂ f w) (h0 : f w ∈ Complex.slitPlane) (c : ℂ) (i : Fin n) :
    coordDeriv i (fun v => f v ^ c) w = c * f w ^ (c - 1) * coordDeriv i f w := by
  unfold coordDeriv
  have hdiff : HasFDerivAt (fun v => f v ^ c) ((c * f w ^ (c - 1)) • fderiv ℂ f w) w := by
    have h1 := hf.hasFDerivAt.cpow (hasFDerivAt_const c w) h0
    convert h1 using 1
    ext v
    simp [smul_eq_mul]
  rw [hdiff.fderiv]
  simp [smul_eq_mul]

theorem coordDeriv_clog {n : ℕ} {f : ComplexSpace n → ℂ} {w : ComplexSpace n}
    (hf : DifferentiableAt ℂ f w) (h0 : f w ∈ Complex.slitPlane) (i : Fin n) :
    coordDeriv i (fun v => Complex.log (f v)) w = coordDeriv i f w / f w := by
  unfold coordDeriv
  have hdiff : HasFDerivAt (fun v => Complex.log (f v)) ((f w)⁻¹ • fderiv ℂ f w) w :=
    hf.hasFDerivAt.clog h0
  rw [hdiff.fderiv]
  simp [div_eq_inv_mul, smul_eq_mul]

theorem rateEuler_congr {k r : ℕ} (rt : Fin r → ℚ) {f g : ComplexSpace (k + r + 1) → ℂ}
    {U : Set (ComplexSpace (k + r + 1))} (hU : IsOpen U)
    (hfg : ∀ y ∈ U, f y = g y) {x : ComplexSpace (k + r + 1)} (hx : x ∈ U) :
    rateEuler rt f x = rateEuler rt g x := by
  have heq : f =ᶠ[nhds x] g := by
    filter_upwards [hU.mem_nhds hx] with y hy using hfg y hy
  unfold rateEuler coordDeriv
  have hfderiv : fderiv ℂ f x = fderiv ℂ g x := heq.fderiv_eq
  rw [hfderiv]

theorem rateEuler_add {k r : ℕ} (rt : Fin r → ℚ) {f g : ComplexSpace (k + r + 1) → ℂ}
    {w : ComplexSpace (k + r + 1)} (hf : DifferentiableAt ℂ f w) (hg : DifferentiableAt ℂ g w) :
    rateEuler rt (fun v => f v + g v) w = rateEuler rt f w + rateEuler rt g w := by
  unfold rateEuler
  simp_rw [coordDeriv_add hf hg]
  simp only [mul_add, Finset.sum_add_distrib]

theorem rateEuler_mul {k r : ℕ} (rt : Fin r → ℚ) {f g : ComplexSpace (k + r + 1) → ℂ}
    {w : ComplexSpace (k + r + 1)} (hf : DifferentiableAt ℂ f w) (hg : DifferentiableAt ℂ g w) :
    rateEuler rt (fun v => f v * g v) w = f w * rateEuler rt g w + g w * rateEuler rt f w := by
  unfold rateEuler
  simp_rw [coordDeriv_mul hf hg]
  have h1 : (∑ j : Fin r, (rt j : ℂ) * argProfC w j * (f w * coordDeriv (Fin.castAdd 1 (Fin.natAdd k j)) g w +
      g w * coordDeriv (Fin.castAdd 1 (Fin.natAdd k j)) f w)) =
    (∑ j : Fin r, (f w * ((rt j : ℂ) * argProfC w j * coordDeriv (Fin.castAdd 1 (Fin.natAdd k j)) g w) +
      g w * ((rt j : ℂ) * argProfC w j * coordDeriv (Fin.castAdd 1 (Fin.natAdd k j)) f w))) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

theorem rateEuler_cpow_const {k r : ℕ} (rt : Fin r → ℚ) {f : ComplexSpace (k + r + 1) → ℂ}
    {w : ComplexSpace (k + r + 1)} (hf : DifferentiableAt ℂ f w) (h0 : f w ∈ Complex.slitPlane) (c : ℂ) :
    rateEuler rt (fun v => f v ^ c) w = (c * f w ^ (c - 1)) * rateEuler rt f w := by
  unfold rateEuler
  simp_rw [coordDeriv_cpow_const hf h0]
  have h1 : (∑ j : Fin r, (rt j : ℂ) * argProfC w j * (c * f w ^ (c - 1) * coordDeriv (Fin.castAdd 1 (Fin.natAdd k j)) f w)) =
    (∑ j : Fin r, (c * f w ^ (c - 1)) * ((rt j : ℂ) * argProfC w j * coordDeriv (Fin.castAdd 1 (Fin.natAdd k j)) f w)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h1, ← Finset.mul_sum]

theorem rateEuler_clog {k r : ℕ} (rt : Fin r → ℚ) {f : ComplexSpace (k + r + 1) → ℂ}
    {w : ComplexSpace (k + r + 1)} (hf : DifferentiableAt ℂ f w) (h0 : f w ∈ Complex.slitPlane) :
    rateEuler rt (fun v => Complex.log (f v)) w = rateEuler rt f w / f w := by
  unfold rateEuler
  simp_rw [coordDeriv_clog hf h0]
  have h1 : (∑ j : Fin r, (rt j : ℂ) * argProfC w j * (coordDeriv (Fin.castAdd 1 (Fin.natAdd k j)) f w / f w)) =
    (∑ j : Fin r, (rt j : ℂ) * argProfC w j * coordDeriv (Fin.castAdd 1 (Fin.natAdd k j)) f w) / f w := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h1]

/-- The rate Euler derivative of `H = H₀ h^λ + R log h`, with `H₀` reading
only the ordinary block. Source: 10-terminal.tex:276–295. -/
theorem rateEuler_shift_eq {k r : ℕ} (rt : Fin r → ℚ) (lam : ℚ) {U : Set (ComplexSpace (k + r + 1))}
    (hU : IsOpen U) {pot rest shift : ComplexSpace (k + r + 1) → ℂ}
    (hpot : AnalyticOnNhd ℂ pot U) (hrest : AnalyticOnNhd ℂ rest U)
    (hshift : AnalyticOnNhd ℂ shift U) (hzero : ∀ w ∈ U, zeroProfC w ∈ U)
    (heq : ∀ w ∈ U, pot w = pot (zeroProfC w) * shift w ^ ((lam : ℚ) : ℂ) +
      rest w * Complex.log (shift w))
    (hnear : ∀ w ∈ U, ‖shift w - 1‖ ≤ 1 / 2) {w : ComplexSpace (k + r + 1)} (hw : w ∈ U) :
    rateEuler rt pot w =
      pot (zeroProfC w) * ((lam : ℂ) * shift w ^ (((lam : ℚ) : ℂ) - 1)) * rateEuler rt shift w +
        rateEuler rt rest w * Complex.log (shift w) +
        rest w * (rateEuler rt shift w / shift w) := by
  have hpot_diff : DifferentiableAt ℂ pot (zeroProfC w) :=
    (hpot (zeroProfC w) (hzero w hw)).differentiableAt
  have hpot0_diff : DifferentiableAt ℂ (fun v => pot (zeroProfC v)) w :=
    hpot_diff.comp w (zeroProfCLM k r).differentiableAt
  have hshift_diff : DifferentiableAt ℂ shift w :=
    (hshift w hw).differentiableAt
  have hrest_diff : DifferentiableAt ℂ rest w :=
    (hrest w hw).differentiableAt
  have hslit : shift w ∈ Complex.slitPlane :=
    mem_slitPlane_of_near (hnear w hw)
  have hpow_diff : DifferentiableAt ℂ (fun v => shift v ^ ((lam : ℚ) : ℂ)) w :=
    hshift_diff.cpow_const hslit
  have hlog_diff : DifferentiableAt ℂ (fun v => Complex.log (shift v)) w :=
    hshift_diff.clog hslit
  have hterm1_diff : DifferentiableAt ℂ (fun v => pot (zeroProfC v) * shift v ^ ((lam : ℚ) : ℂ)) w :=
    hpot0_diff.mul hpow_diff
  have hterm2_diff : DifferentiableAt ℂ (fun v => rest v * Complex.log (shift v)) w :=
    hrest_diff.mul hlog_diff
  rw [rateEuler_congr rt hU heq hw]
  rw [rateEuler_add rt hterm1_diff hterm2_diff]
  rw [rateEuler_mul rt hpot0_diff hpow_diff]
  rw [rateEuler_comp_zeroProfC rt hpot_diff, mul_zero, add_zero]
  rw [rateEuler_cpow_const rt hshift_diff hslit ((lam : ℚ) : ℂ)]
  rw [rateEuler_mul rt hrest_diff hlog_diff]
  rw [rateEuler_clog rt hshift_diff hslit]
  ring

end Hilbert16.BoxKernels
