import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.PowerAnnuli.OrdinaryBall
import Hilbert16.TerminalAnnuli.AnnulusData
/-!
# The ordinary-ball room of an annulus form

The larger factor ball of an annulus form contains every argument whose
ordinary block lies within twice the radius of the ordinary block of the
center and whose profiles and state lie within half the radius of zero.
Source: 09-subdivision.tex:233-254.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (argOrdC argProfC)

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

private theorem fin_one_eq_zero (t : Fin 1) : t = 0 := by
  apply Fin.ext
  have hv : t.val < 1 := t.isLt
  cases h : t.val with
  | zero => rfl
  | succ n =>
    rw [h] at hv
    exact False.elim ((Nat.not_lt_zero n) (Nat.lt_of_succ_lt_succ hv))

private theorem fin_last_eq_natAdd (n : ℕ) :
    (Fin.last n : Fin (n + 1)) = Fin.natAdd n (0 : Fin 1) := by
  ext
  simp [Fin.last, Fin.natAdd]

private theorem argOrdC_sub {k r : ℕ} (w z : ComplexSpace (k + r + 1)) :
    argOrdC (w - z) = argOrdC w - argOrdC z := by
  funext i
  rfl

private theorem argProfC_add {k r : ℕ} (w z : ComplexSpace (k + r + 1)) :
    argProfC (w + z) = argProfC w + argProfC z := by
  funext j
  rfl

private theorem sub_argOrdC_coord {k r : ℕ} (w z : ComplexSpace (k + r + 1)) (i : Fin k) :
    (w - z) (Fin.castAdd 1 (Fin.castAdd r i)) = (argOrdC w - argOrdC z) i :=
  rfl

private theorem sub_argProfC_coord {k r : ℕ} (w z : ComplexSpace (k + r + 1)) (j : Fin r) :
    (w - z) (Fin.castAdd 1 (Fin.natAdd k j)) = (argProfC w - argProfC z) j :=
  rfl

private theorem norm_argOrdC_le {k r : ℕ} (w : ComplexSpace (k + r + 1)) :
    ‖argOrdC w‖ ≤ ‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr fun i => ?_
  change ‖w (Fin.castAdd 1 (Fin.castAdd r i))‖ ≤ ‖w‖
  exact norm_le_pi_norm _ _

private theorem norm_argProfC_le {k r : ℕ} (w : ComplexSpace (k + r + 1)) :
    ‖argProfC w‖ ≤ ‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr fun j => ?_
  change ‖w (Fin.castAdd 1 (Fin.natAdd k j))‖ ≤ ‖w‖
  exact norm_le_pi_norm _ _

private theorem argOrdC_arguments {k r : ℕ} (q : Space k) (X : Space r) (z : ℝ) :
    argOrdC (complexify (Fin.append (Fin.append q X) (fun _ : Fin 1 => z))) = complexify q := by
  funext i
  simp only [argOrdC, complexify]
  rw [Fin.append_left, Fin.append_left]

private theorem argProfC_arguments {k r : ℕ} (q : Space k) (X : Space r) (z : ℝ) :
    argProfC (complexify (Fin.append (Fin.append q X) (fun _ : Fin 1 => z))) = complexify X := by
  funext j
  simp only [argProfC, complexify]
  rw [Fin.append_left, Fin.append_right]

private theorem complexify_append_last {k r : ℕ} (q : Space k) (X : Space r) (z : ℝ) :
    complexify (Fin.append (Fin.append q X) (fun _ : Fin 1 => z)) (Fin.last (k + r)) = (z : ℂ) := by
  have hl : (Fin.last (k + r) : Fin (k + r + 1)) = Fin.natAdd (k + r) (0 : Fin 1) :=
    fin_last_eq_natAdd _
  rw [hl]
  simp [complexify, Fin.append_right]

/- Proof sketch. Take `c := argOrdC N.factor.center` and `R := N.factor.radius`.
For `x ∈ P.region` let `w₀ := complexify (N.factor.arguments p X 0)` with
`X := N.profiles.value p τ z`; `(N.bounds x hx).2.1` puts `w₀` in
`ball N.factor.center R` (sup norm), so every block of `w₀ - center` has norm
`< R`: this gives `‖complexify (ordinary p) - c‖ < R` (the ordinary block of
`w₀` is `complexify (ordinary p)`), `‖argProfC center‖ < R + ε` (the profile
block of `w₀` has norm `≤ ε` by `(N.bounds x hx).1`) and `‖center last‖ < R`
(the state slot of `w₀` is `0`). For `w ∈ ordBallSet c (2R) (2 (R/4))` every
block of `w - center` then has norm `< 2R` (ordinary: `< 2R`; profiles:
`< R/2 + R + ε < 2R` since `ε < R/4`; state: `< R/2 + R`), so `w` lies in
`ball center (2R) ⊆ N.factor.field.domain` by `N.factor.larger_room`. The
factor of `formData` has the field `N.factor.field` and the ordinary block
`N.factor.ordinary` (definitional). Use `pi_norm_lt_iff` and `Fin.addCases`
to split sup norms into blocks. -/
private theorem formData_ballRoom_aux {ε : ℝ} (N : AnnulusForm P ε) (hε : ε < N.factor.radius / 4)
    (hε0 : 0 ≤ ε) :
    0 < N.factor.radius ∧ ∃ c : ComplexSpace N.factor.ordinaryCount, ∀ x ∈ P.region,
      ‖complexify (N.factor.ordinary (fun j => x (Fin.castAdd 2 j))) - c‖ < N.factor.radius ∧
        ordBallSet (r := N.profiles.count) c (2 * N.factor.radius) (2 * (N.factor.radius / 4)) ⊆
          N.factor.field.domain := by
  have hRpos : 0 < N.factor.radius := N.factor.radius_positive
  refine ⟨hRpos, argOrdC N.factor.center, ?_⟩
  intro x hx
  obtain ⟨hX, hball, -⟩ := N.bounds x hx
  rw [mem_ball, dist_eq_norm] at hball
  let p : Space a := fun j : Fin a => x (Fin.castAdd 2 j)
  let X : Space N.profiles.count :=
    N.profiles.value p (P.coordinate x).1 (P.coordinate x).2
  let w0 : ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1) :=
    complexify (N.factor.arguments p X 0)
  have hw0 : ‖w0 - N.factor.center‖ < N.factor.radius := hball
  have hOrdW0 : argOrdC w0 = complexify (N.factor.ordinary p) := by
    dsimp [w0, ScalarFactor.arguments]
    exact argOrdC_arguments (N.factor.ordinary p) X 0
  have hProfW0 : argProfC w0 = complexify X := by
    dsimp [w0, ScalarFactor.arguments]
    exact argProfC_arguments (N.factor.ordinary p) X 0
  have hLast0 : w0 (Fin.last (N.factor.ordinaryCount + N.profiles.count)) = 0 := by
    dsimp [w0, ScalarFactor.arguments]
    exact complexify_append_last (N.factor.ordinary p) X 0
  have hProfNorm : ‖argProfC w0‖ ≤ ε := by
    rw [hProfW0]
    refine (pi_norm_le_iff_of_nonneg hε0).mpr fun j => ?_
    simpa [complexify, Complex.norm_real, Real.norm_eq_abs] using (hX j).le
  have hCentProf : ‖argProfC N.factor.center‖ < N.factor.radius + ε := by
    have hRev : ‖N.factor.center - w0‖ < N.factor.radius := by
      rw [norm_sub_rev]
      exact hw0
    have hNear : ‖argProfC (N.factor.center - w0)‖ < N.factor.radius :=
      lt_of_le_of_lt (norm_argProfC_le _) hRev
    calc ‖argProfC N.factor.center‖
        = ‖argProfC (N.factor.center - w0) + argProfC w0‖ := by
            rw [← argProfC_add, sub_add_cancel]
      _ ≤ ‖argProfC (N.factor.center - w0)‖ + ‖argProfC w0‖ := norm_add_le _ _
      _ < N.factor.radius + ε := by linarith [hNear, hProfNorm]
  have hLastC : ‖N.factor.center (Fin.last _)‖ < N.factor.radius := by
    have hle : ‖(w0 - N.factor.center) (Fin.last _)‖ ≤ ‖w0 - N.factor.center‖ :=
      norm_le_pi_norm _ _
    have heq : (w0 - N.factor.center) (Fin.last _) = -(N.factor.center (Fin.last _)) := by
      rw [Pi.sub_apply, hLast0, zero_sub]
    rw [heq, norm_neg] at hle
    exact lt_of_le_of_lt hle hw0
  refine ⟨?_, ?_⟩
  · rw [← hOrdW0, ← argOrdC_sub]
    exact lt_of_le_of_lt (norm_argOrdC_le (w0 - N.factor.center)) hw0
  · intro w hw
    simp only [ordBallSet] at hw
    obtain ⟨hordw, hprofw, hstatew⟩ := hw
    apply N.factor.larger_room
    rw [mem_ball, dist_eq_norm]
    refine (pi_norm_lt_iff (by linarith : 0 < 2 * N.factor.radius)).mpr fun l => ?_
    refine Fin.addCases (fun m => ?_) (fun t => ?_) l
    · refine Fin.addCases (fun n => ?_) (fun j => ?_) m
      · rw [sub_argOrdC_coord]
        exact lt_of_le_of_lt (norm_le_pi_norm _ n) hordw
      · rw [sub_argProfC_coord]
        have hBlock : ‖argProfC w - argProfC N.factor.center‖ < 2 * N.factor.radius := by
          have hsum : ‖argProfC w - argProfC N.factor.center‖ <
              2 * (N.factor.radius / 4) + (N.factor.radius + ε) := by
            calc ‖argProfC w - argProfC N.factor.center‖
                ≤ ‖argProfC w‖ + ‖argProfC N.factor.center‖ := norm_sub_le _ _
              _ < 2 * (N.factor.radius / 4) + (N.factor.radius + ε) := by
                  linarith [hprofw, hCentProf]
          exact lt_trans hsum (by linarith)
        exact lt_of_le_of_lt (norm_le_pi_norm _ j) hBlock
    · have hidx : Fin.natAdd (N.factor.ordinaryCount + N.profiles.count) t =
          Fin.last (N.factor.ordinaryCount + N.profiles.count) := by
        rw [fin_one_eq_zero t]
        exact (fin_last_eq_natAdd _).symm
      rw [hidx, Pi.sub_apply]
      calc ‖w (Fin.last _) - N.factor.center (Fin.last _)‖
          ≤ ‖w (Fin.last _)‖ + ‖N.factor.center (Fin.last _)‖ := norm_sub_le _ _
        _ < 2 * (N.factor.radius / 4) + N.factor.radius := add_lt_add hstatew hLastC
        _ < 2 * N.factor.radius := by linarith

theorem formData_ballRoom {ε : ℝ} (N : AnnulusForm P ε) (hε : ε < N.factor.radius / 4)
    (hε0 : 0 ≤ ε) :
    OrdinaryBallRoom (formData N hε hε0) N.factor.radius (N.factor.radius / 4) :=
  formData_ballRoom_aux N hε hε0

end Hilbert16.PowerAnnuli
