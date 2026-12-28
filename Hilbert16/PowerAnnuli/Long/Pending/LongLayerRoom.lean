import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.LayerSpec
import Hilbert16.PowerAnnuli.Long.LongFactor
import Hilbert16.TerminalAnnuli.L3Cell
/-!
# Room of the long layer field at a center

At a state center `y₀` with `|y₀| ≤ Y`, an ordinary center `O₀` in the closure
of a set of ordinary centers with doubled factor room, and profile constants
`c₀` whose actual size `|c₀_j| e^{β_j y₀}` is at most `εc`, small monomial,
state and parameter radii keep every admitted layer argument in the domain of
the box layer field built from the long factor.
Source: 10-terminal.tex:179-194, 430-468.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.BoxKernels Set Metric

/-
Proof sketch. Let `w` be the appended point. Unfold `boxLayerField`: the domain is
`{w | ‖blM r (k + r) w 0‖ < 2 * ρm} ∩ blArgs r (k + r) ⁻¹' (longFactor F e β Z).domain`, and
`longFactor` domain is `{‖lfZ‖ < Z} ∩ lfArgs β ⁻¹' F.domain` (as in
`BoxKernels.boxLayer_room`, simp with `blM, blE, blH, blArgs, blEta, blZ`).
* `blM w 0 = E 0 + H 0`, norm `< 2 ρm` by `norm_le_pi_norm`.
* `lfZ (blArgs w) = z`, `‖z‖ ≤ |y₀| + ‖z - y₀‖ < Y + 3/2 ≤ Z`.
* Pick `O' ∈ ordSet` with `‖O₀ - O'‖ < R₀ / 2` (`Metric.mem_closure_iff`); show
  `lfArgs β (blArgs w) ∈ ball (cellCenter O') (2 R₀)` by `pi_norm_lt_iff`, then `hroom`.
  Ordinary coordinates: `‖η_l - O'_l‖ < ρp + R₀ / 2 ≤ 3/2 R₀`.
  Profile coordinate `j`: with `X = E j.succ + H j.succ`, `c = η (natAdd k j)`,
  `‖(X + c) e^{β z}‖ ≤ (‖X‖ + ‖c - c₀ j‖) e^{|β| ‖z‖} + |c₀ j| e^{β Re z}`,
  `e^{|β| ‖z‖} ≤ e^{|β| (Y + 2)}` and `e^{β Re z} = e^{β y₀} e^{β (Re z - y₀)} ≤ e^{β y₀} e^{2 |β|}`
  (`norm_cexp_mul_le`, `Complex.norm_exp`, `|Re z - y₀| ≤ ‖z - y₀‖ < 3/2`); so the coordinate is
  `< R₀ / 2 + R₀ / 2` by `hsmall` and `hε`, `hc₀`. Last coordinate is `0`.
-/
theorem long_layer_room {r k : ℕ} (F : BoundedAnalyticField (k + r + 1)) (R₀ : ℝ)
    (ordSet : Set (Space k)) (hroom : ∀ O ∈ ordSet, ball (cellCenter (r := r) O) (2 * R₀) ⊆ F.domain)
    (hR₀ : 0 < R₀) (e : ℝ) (β : Fin r → ℝ) (εc Y Z ρs ρp ρm κ : ℝ) (hρm : 0 < ρm)
    (hρs : ρs ≤ 1 / 2) (hρp : ρp ≤ R₀) (hZ : Y + 2 ≤ Z)
    (hε : ∀ j, εc * Real.exp (2 * |β j|) < R₀ / 2)
    (hsmall : ∀ j, (2 * ρm + ρp) * Real.exp (|β j| * (Y + 2)) < R₀ / 2)
    (y₀ : ℝ) (O₀ : Space k) (c₀ : Space r) (hy₀ : |y₀| ≤ Y) (hO₀ : O₀ ∈ closure ordSet)
    (hc₀ : ∀ j, |c₀ j| * Real.exp (β j * y₀) ≤ εc)
    (t z : ℂ) (E H : ComplexSpace (r + 1)) (η : ComplexSpace (k + r))
    (hE : ‖E‖ < ρm) (hH : ‖H‖ < ρm) (hz : ‖z - (y₀ : ℂ)‖ < ρs + 2 * ρs)
    (hη : ‖η - complexify (Fin.append O₀ c₀)‖ < ρp) :
    Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => t) E) H)
      (fun _ : Fin 1 => z)) η ∈
      (boxLayerField (longFactor F e β Z) κ (2 * ρm) (by positivity)).domain := by
  let w := Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => t) E) H)
    (fun _ : Fin 1 => z)) η
  have hM : blM r (k + r) w 0 = E 0 + H 0 := by
    simp [w, blM, blE, blH]
  have hMnorm : ‖blM r (k + r) w 0‖ < 2 * ρm := by
    rw [hM]
    calc
      ‖E 0 + H 0‖ ≤ ‖E 0‖ + ‖H 0‖ := norm_add_le _ _
      _ ≤ ‖E‖ + ‖H‖ := add_le_add (norm_le_pi_norm E 0) (norm_le_pi_norm H 0)
      _ < ρm + ρm := add_lt_add hE hH
      _ = 2 * ρm := by ring
  have hArgs : blArgs r (k + r) w =
      Fin.append (Fin.append η (fun j => E j.succ + H j.succ)) (fun _ : Fin 1 => z) := by
    funext idx
    refine Fin.addCases (fun m => ?_) (fun m => ?_) idx
    · refine Fin.addCases (fun l => ?_) (fun j => ?_) m
      · simp [w, blArgs, blEta]
      · simp [w, blArgs, blM, blE, blH]
    · have hm : m = 0 := Subsingleton.elim _ _
      subst hm
      simp [w, blArgs, blZ]
  have hzNorm : ‖z‖ < Y + 2 := by
    have hyNorm : ‖(y₀ : ℂ)‖ ≤ Y := by simpa [Complex.norm_real] using hy₀
    calc
      ‖z‖ = ‖(z - (y₀ : ℂ)) + (y₀ : ℂ)‖ := by congr 1 <;> ring
      _ ≤ ‖z - (y₀ : ℂ)‖ + ‖(y₀ : ℂ)‖ := norm_add_le _ _
      _ < (ρs + 2 * ρs) + Y := add_lt_add_of_lt_of_le hz hyNorm
      _ ≤ Y + 2 := by nlinarith [hρs]
  have hReNorm : |z.re - y₀| < 2 := by
    have hle : |z.re - y₀| ≤ ‖z - (y₀ : ℂ)‖ := by
      simpa using Complex.abs_re_le_norm (z - (y₀ : ℂ))
    have hrad : ρs + 2 * ρs ≤ 2 := by nlinarith [hρs]
    exact lt_of_le_of_lt hle (lt_of_lt_of_le hz hrad)
  obtain ⟨O', hO', hOdistRaw⟩ :=
    Metric.mem_closure_iff.mp hO₀ (R₀ / 2) (by positivity)
  have hOdist : ‖O₀ - O'‖ < R₀ / 2 := by
    have hnorm : dist O₀ O' < R₀ / 2 := by simpa [dist_comm] using hOdistRaw
    simpa [dist_eq_norm] using hnorm
  have hOcoord : ∀ l, ‖(O₀ l : ℂ) - (O' l : ℂ)‖ < R₀ / 2 := by
    intro l
    have h := lt_of_le_of_lt (norm_le_pi_norm (O₀ - O') l) hOdist
    have hreal : ‖O₀ l - O' l‖ < R₀ / 2 := by
      simpa only [Pi.sub_apply] using h
    simpa only [← Complex.ofReal_sub, Complex.norm_real] using hreal
  have hηOrd : ∀ l, ‖η (Fin.castAdd r l) - (O' l : ℂ)‖ < 2 * R₀ := by
    intro l
    have hηl : ‖η (Fin.castAdd r l) - (O₀ l : ℂ)‖ < ρp := by
      have h := lt_of_le_of_lt
        (norm_le_pi_norm (η - complexify (Fin.append O₀ c₀)) (Fin.castAdd r l)) hη
      simpa [complexify, Fin.append_left] using h
    calc
      ‖η (Fin.castAdd r l) - (O' l : ℂ)‖ ≤
          ‖η (Fin.castAdd r l) - (O₀ l : ℂ)‖ + ‖(O₀ l : ℂ) - (O' l : ℂ)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ρp + R₀ / 2 := add_lt_add hηl (hOcoord l)
      _ ≤ R₀ + R₀ / 2 := add_le_add hρp le_rfl
      _ < 2 * R₀ := by linarith [hR₀]
  have hηProf : ∀ j, ‖η (Fin.natAdd k j) - (c₀ j : ℂ)‖ < ρp := by
    intro j
    have h := lt_of_le_of_lt
      (norm_le_pi_norm (η - complexify (Fin.append O₀ c₀)) (Fin.natAdd k j)) hη
    simpa [complexify, Fin.append_right] using h
  have hExp (j : Fin r) :
      ‖Complex.exp ((β j : ℂ) * z)‖ ≤ Real.exp (|β j| * (Y + 2)) := by
    calc
      ‖Complex.exp ((β j : ℂ) * z)‖ ≤ Real.exp (|β j| * ‖z‖) := norm_cexp_mul_le _ _
      _ ≤ Real.exp (|β j| * (Y + 2)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hzNorm.le (abs_nonneg _))
  have hExpCenter (j : Fin r) :
      ‖Complex.exp ((β j : ℂ) * z)‖ ≤
        Real.exp (β j * y₀) * Real.exp (2 * |β j|) := by
    rw [Complex.norm_exp]
    have hre : ((β j : ℂ) * z).re = β j * z.re := by simp
    rw [hre]
    calc
      Real.exp (β j * z.re) ≤ Real.exp (β j * y₀ + 2 * |β j|) := by
        apply Real.exp_le_exp.mpr
        have hprod : β j * (z.re - y₀) ≤ |β j| * |z.re - y₀| := by
          calc
            β j * (z.re - y₀) ≤ |β j * (z.re - y₀)| := le_abs_self _
            _ = |β j| * |z.re - y₀| := abs_mul _ _
        calc
          β j * z.re = β j * y₀ + β j * (z.re - y₀) := by ring
          _ ≤ β j * y₀ + |β j| * |z.re - y₀| := add_le_add_right hprod (β j * y₀)
          _ ≤ β j * y₀ + |β j| * 2 :=
            add_le_add_right (mul_le_mul_of_nonneg_left hReNorm.le (abs_nonneg _))
              (β j * y₀)
          _ = β j * y₀ + 2 * |β j| := by ring
      _ = Real.exp (β j * y₀) * Real.exp (2 * |β j|) := Real.exp_add _ _
  have hProfile : ∀ j : Fin r,
      ‖((E j.succ + H j.succ) + η (Fin.natAdd k j)) *
        Complex.exp ((β j : ℂ) * z)‖ < R₀ := by
    intro j
    let X : ℂ := E j.succ + H j.succ
    let c : ℂ := η (Fin.natAdd k j)
    have hX : ‖X‖ < 2 * ρm := by
      dsimp [X]
      calc
        ‖E j.succ + H j.succ‖ ≤ ‖E j.succ‖ + ‖H j.succ‖ := norm_add_le _ _
        _ ≤ ‖E‖ + ‖H‖ := add_le_add (norm_le_pi_norm E _) (norm_le_pi_norm H _)
        _ < ρm + ρm := add_lt_add hE hH
        _ = 2 * ρm := by ring
    have hc : ‖c - (c₀ j : ℂ)‖ < ρp := by
      dsimp [c]
      exact hηProf j
    have hcoef : ‖X‖ + ‖c - (c₀ j : ℂ)‖ < 2 * ρm + ρp := add_lt_add hX hc
    have hfirst : ‖(X + (c - (c₀ j : ℂ))) * Complex.exp ((β j : ℂ) * z)‖ <
        (2 * ρm + ρp) * Real.exp (|β j| * (Y + 2)) := by
      calc
        ‖(X + (c - (c₀ j : ℂ))) * Complex.exp ((β j : ℂ) * z)‖ =
            ‖X + (c - (c₀ j : ℂ))‖ * ‖Complex.exp ((β j : ℂ) * z)‖ := norm_mul _ _
        _ ≤ (‖X‖ + ‖c - (c₀ j : ℂ)‖) * ‖Complex.exp ((β j : ℂ) * z)‖ :=
          mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
        _ ≤ (‖X‖ + ‖c - (c₀ j : ℂ)‖) * Real.exp (|β j| * (Y + 2)) :=
          mul_le_mul_of_nonneg_left (hExp j) (add_nonneg (norm_nonneg _) (norm_nonneg _))
        _ < (2 * ρm + ρp) * Real.exp (|β j| * (Y + 2)) :=
          mul_lt_mul_of_pos_right hcoef (Real.exp_pos _)
    have hsecond : ‖(c₀ j : ℂ) * Complex.exp ((β j : ℂ) * z)‖ ≤
        εc * Real.exp (2 * |β j|) := by
      calc
        ‖(c₀ j : ℂ) * Complex.exp ((β j : ℂ) * z)‖ =
            |c₀ j| * ‖Complex.exp ((β j : ℂ) * z)‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ |c₀ j| * (Real.exp (β j * y₀) * Real.exp (2 * |β j|)) :=
          mul_le_mul_of_nonneg_left (hExpCenter j) (abs_nonneg _)
        _ = (|c₀ j| * Real.exp (β j * y₀)) * Real.exp (2 * |β j|) := by ring
        _ ≤ εc * Real.exp (2 * |β j|) :=
          mul_le_mul_of_nonneg_right (hc₀ j) (Real.exp_nonneg _)
    have hsplit : (X + c) * Complex.exp ((β j : ℂ) * z) =
        (X + (c - (c₀ j : ℂ))) * Complex.exp ((β j : ℂ) * z) +
          (c₀ j : ℂ) * Complex.exp ((β j : ℂ) * z) := by ring
    calc
      ‖((E j.succ + H j.succ) + η (Fin.natAdd k j)) *
          Complex.exp ((β j : ℂ) * z)‖ =
        ‖(X + c) * Complex.exp ((β j : ℂ) * z)‖ := by simp [X, c]
      _ = ‖(X + (c - (c₀ j : ℂ))) * Complex.exp ((β j : ℂ) * z) +
          (c₀ j : ℂ) * Complex.exp ((β j : ℂ) * z)‖ := by rw [hsplit]
      _ ≤ ‖(X + (c - (c₀ j : ℂ))) * Complex.exp ((β j : ℂ) * z)‖ +
          ‖(c₀ j : ℂ) * Complex.exp ((β j : ℂ) * z)‖ := norm_add_le _ _
      _ < (2 * ρm + ρp) * Real.exp (|β j| * (Y + 2)) +
          εc * Real.exp (2 * |β j|) := add_lt_add_of_lt_of_le hfirst hsecond
      _ < R₀ := by linarith [hsmall j, hε j]
  have hlfZ : lfZ r k (blArgs r (k + r) w) = z := by
    rw [hArgs]
    simp [lfZ]
  change ‖blM r (k + r) w 0‖ < 2 * ρm ∧
    blArgs r (k + r) w ∈ (longFactor F e β Z).domain
  refine ⟨hMnorm, ?_⟩
  change ‖lfZ r k (blArgs r (k + r) w)‖ < Z ∧
    lfArgs β (blArgs r (k + r) w) ∈ F.domain
  constructor
  · rw [hlfZ]
    exact lt_of_lt_of_le hzNorm hZ
  · rw [hArgs]
    apply hroom O' hO'
    rw [Metric.mem_ball, dist_eq_norm]
    apply (pi_norm_lt_iff (by positivity : (0 : ℝ) < 2 * R₀)).mpr
    intro idx
    refine Fin.addCases (fun m => ?_) (fun m => ?_) idx
    · refine Fin.addCases (fun l => ?_) (fun j => ?_) m
      · simpa [lfArgs, lfO, cellCenter, complexify, Fin.append_left, Fin.append_right] using
          hηOrd l
      · have hprofj : ‖((E j.succ + H j.succ) + η (Fin.natAdd k j)) *
            Complex.exp ((β j : ℂ) * z)‖ < 2 * R₀ :=
          lt_of_lt_of_le (hProfile j) (by linarith [hR₀])
        simpa [lfArgs, lfX, lfC, lfZ, cellCenter, complexify,
          Fin.append_left, Fin.append_right] using hprofj
    · have hm : m = 0 := Subsingleton.elim _ _
      subst hm
      simp [lfArgs, lfO, lfX, lfC, lfZ, cellCenter, complexify,
        Fin.append_left, Fin.append_right]
      exact hR₀

end Hilbert16.PowerAnnuli
