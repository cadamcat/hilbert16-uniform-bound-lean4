import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.LayerSpec
/-!
# Room of the box layer field at a spec center

With a state center and an ordinary center within the factor room radius of
the factor center, profile coordinates of the center below three halves of
the radius, profile radius a quarter, and state, slack and parameter radii an
eighth of the radius, every admitted layer argument lies in the domain of the
box layer field with amplitude bound the radius.
Source: 10-terminal.tex:179-194.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set Metric

/-
Proof sketch. Let `w` be the appended point. The domain is
`{w | ‖blM r k w 0‖ < ρ} ∩ blArgs r k ⁻¹' F.domain` (unfold `boxLayerField`).
* `blM r k w 0 = E 0 + H 0` (simp with `blM, blE, blH, Fin.append_left, Fin.append_right`);
  `‖E 0 + H 0‖ ≤ ‖E‖ + ‖H‖ < ρ / 2 < ρ` (`norm_le_pi_norm`).
* `blArgs r k w = Fin.append (Fin.append η (fun j => E j.succ + H j.succ)) (fun _ => z)`
  (funext + `Fin.addCases`, simp with `blArgs, blEta, blM, blE, blH, blZ`); apply `hroom` and show it
  lies in `ball c (2 * ρ)` by `pi_norm_lt_iff`: the `η` coordinates are within
  `ρ / 8 + ρ` of `c` (triangle inequality with `complexify pc`, using `hη` and `hpc`), the profile
  coordinates within `ρ / 4 + ρ / 4 + 3 / 2 * ρ` (using `hX`), the state within `3 / 8 * ρ + ρ`
  (`ρ/8 + 2 * (ρ/8)` from `hz`, and `hsc`).
-/
theorem boxLayer_room {r k : ℕ} (F : BoundedAnalyticField (k + r + 1)) (c : ComplexSpace (k + r + 1))
    (ρ : ℝ) (hρ : 0 < ρ) (hroom : ball c (2 * ρ) ⊆ F.domain) (κ : ℝ) (sc : ℝ) (pc : Space k)
    (hsc : ‖(sc : ℂ) - c (Fin.last _)‖ ≤ ρ)
    (hpc : ∀ l, ‖(pc l : ℂ) - c (Fin.castAdd 1 (Fin.castAdd r l))‖ ≤ ρ)
    (hX : ∀ j, ‖c (Fin.castAdd 1 (Fin.natAdd k j))‖ < 3 / 2 * ρ)
    (t z : ℂ) (E H : ComplexSpace (r + 1)) (η : ComplexSpace k)
    (hE : ‖E‖ < ρ / 4) (hH : ‖H‖ < ρ / 4)
    (hz : ‖z - (sc : ℂ)‖ < ρ / 8 + 2 * (ρ / 8))
    (hη : ‖η - complexify pc‖ < ρ / 8) :
    Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => t) E) H)
      (fun _ : Fin 1 => z)) η ∈ (boxLayerField F κ ρ hρ).domain := by
  let w := Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => t) E) H)
    (fun _ : Fin 1 => z)) η
  have hM : blM r k w 0 = E 0 + H 0 := by
    simp [w, blM, blE, blH]
  have hMnorm : ‖blM r k w 0‖ < ρ := by
    rw [hM]
    calc
      ‖E 0 + H 0‖ ≤ ‖E 0‖ + ‖H 0‖ := norm_add_le _ _
      _ ≤ ‖E‖ + ‖H‖ := add_le_add (norm_le_pi_norm E 0) (norm_le_pi_norm H 0)
      _ < ρ / 4 + ρ / 4 := add_lt_add hE hH
      _ < ρ := by linarith
  have hArgs : blArgs r k w =
      Fin.append (Fin.append η (fun j => E j.succ + H j.succ)) (fun _ : Fin 1 => z) := by
    funext idx
    refine Fin.addCases (fun m => ?_) (fun m => ?_) idx
    · refine Fin.addCases (fun l => ?_) (fun j => ?_) m
      · simp [w, blArgs, blEta]
      · simp [w, blArgs, blM, blE, blH]
    · have hm : m = 0 := Subsingleton.elim _ _
      subst hm
      simp [w, blArgs, blZ]
  have hηcoord : ∀ l, ‖η l - c (Fin.castAdd 1 (Fin.castAdd r l))‖ < 2 * ρ := by
    intro l
    have hη' : ‖η l - complexify pc l‖ < ρ / 8 :=
      lt_of_le_of_lt (norm_le_pi_norm (η - complexify pc) l) hη
    calc
      ‖η l - c (Fin.castAdd 1 (Fin.castAdd r l))‖ ≤
          ‖η l - complexify pc l‖ +
            ‖complexify pc l - c (Fin.castAdd 1 (Fin.castAdd r l))‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ρ / 8 + ρ := by
        exact add_lt_add_of_lt_of_le hη' (by simpa [complexify] using hpc l)
      _ < 2 * ρ := by linarith
  have hProfCoord : ∀ j, ‖(E j.succ + H j.succ) -
      c (Fin.castAdd 1 (Fin.natAdd k j))‖ < 2 * ρ := by
    intro j
    calc
      ‖(E j.succ + H j.succ) - c (Fin.castAdd 1 (Fin.natAdd k j))‖ ≤
          ‖E j.succ + H j.succ‖ + ‖c (Fin.castAdd 1 (Fin.natAdd k j))‖ :=
        norm_sub_le _ _
      _ ≤ (‖E j.succ‖ + ‖H j.succ‖) +
          ‖c (Fin.castAdd 1 (Fin.natAdd k j))‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ < ρ / 4 + ρ / 4 + 3 / 2 * ρ := by
        have hEj : ‖E j.succ‖ < ρ / 4 := lt_of_le_of_lt (norm_le_pi_norm E _) hE
        have hHj : ‖H j.succ‖ < ρ / 4 := lt_of_le_of_lt (norm_le_pi_norm H _) hH
        exact add_lt_add (add_lt_add hEj hHj) (hX j)
      _ ≤ 2 * ρ := by linarith
  have hlastIdx : Fin.last (k + r) = Fin.natAdd (k + r) (0 : Fin 1) := by
    ext
    simp [Fin.natAdd]
  have hsc' : ‖(sc : ℂ) - c (Fin.natAdd (k + r) (0 : Fin 1))‖ ≤ ρ := by
    rw [← hlastIdx]
    exact hsc
  have hStateCoord : ‖z - c (Fin.natAdd (k + r) (0 : Fin 1))‖ < 2 * ρ := by
    calc
      ‖z - c (Fin.natAdd (k + r) (0 : Fin 1))‖ ≤
          ‖z - (sc : ℂ)‖ + ‖(sc : ℂ) - c (Fin.natAdd (k + r) (0 : Fin 1))‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < (ρ / 8 + 2 * (ρ / 8)) + ρ := add_lt_add_of_lt_of_le hz hsc'
      _ < 2 * ρ := by linarith
  change ‖blM r k w 0‖ < ρ ∧ blArgs r k w ∈ F.domain
  constructor
  · exact hMnorm
  · rw [hArgs]
    apply hroom
    rw [Metric.mem_ball, dist_eq_norm]
    apply (pi_norm_lt_iff (by positivity)).mpr
    intro idx
    refine Fin.addCases (fun m => ?_) (fun m => ?_) idx
    · refine Fin.addCases (fun l => ?_) (fun j => ?_) m
      · simpa using hηcoord l
      · simpa using hProfCoord j
    · have hm : m = 0 := Subsingleton.elim _ _
      subst hm
      simpa only [Pi.sub_apply, Fin.append_right] using hStateCoord

end Hilbert16.BoxKernels
