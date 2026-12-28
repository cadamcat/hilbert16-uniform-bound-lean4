import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.ZeroNozero.ZLayerSpec
/-!
# Rooms of the zero-exponent base and layer fields at a spec center

With a state center and an ordinary center within the factor room radius of
the factor center, profile coordinates of the center below three halves of
the radius, profile radius a quarter, state bound a half and parameter
radius at most an eighth of the radius, and the two prefactor coordinates of
the parameter center below their bounds by the parameter radius, every
admitted base argument lies in the domain of the base field and every
admitted layer argument in the domain of the layer field.
Source: 10-terminal.tex:159-178.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set Metric

/-
Proof sketch (both lemmas; compare `PowerNozero/Pending/BoxLayerRoom.lean`, `boxLayer_room`).
Let `w` be the appended point; unfold `zBaseField` (domain
`{w | ‖zbB k w‖ < bmax} ∩ zbArgs r k ⁻¹' F.domain`) resp. `zLayerField` (domain
`{w | ‖zlB r k w‖ < Bmax} ∩ zlArgs r k ⁻¹' F.domain ∩ zlArgs0 r k ⁻¹' F.domain`).
* Prefactor: `zbB k w = η (Fin.natAdd k 0)` resp. `zlB r k w = η (Fin.natAdd k 1)` (simp with
  `zbB, zlB, Fin.append_left, Fin.append_right`); then
  `‖η i‖ ≤ ‖η i - (pc i : ℂ)‖ + |pc i| < pr + |pc i| ≤ bmax` (resp. `Bmax`), using
  `norm_le_pi_norm (η - complexify pc) i` and `hη`.
* Factor arguments: `zbArgs r k w = Fin.append (Fin.append (fun l => η (Fin.castAdd 2 l)) 0)
  (fun _ => z)`, `zlArgs r k w = Fin.append (Fin.append (fun l => η (Fin.castAdd 2 l))
  (fun j => E j + H j)) (fun _ => z)`, `zlArgs0` with `0` (funext + `Fin.addCases`, simp with
  `zbArgs, zbEta, zbZ, zlArgs, zlArgs0, zlEta, zlE, zlH, zlZ`). Apply `hroom` and show membership
  in `ball c (2 * ρ)` by `pi_norm_lt_iff`: ordinary coordinates within `pr + ρ ≤ ρ / 8 + ρ`
  (triangle inequality with `complexify pc`, `hη`, `hpc`), profile coordinates within
  `3 / 2 * ρ` for `0` (`hX`) and `ρ / 4 + ρ / 4 + 3 / 2 * ρ` (strict, from `hE`, `hH`, `hX`) for
  `E + H`, the state within `ρ / 2 + ρ` (`hz`, `hsc`).
-/
theorem zbase_room {r k : ℕ} (F : BoundedAnalyticField (k + r + 1)) (c : ComplexSpace (k + r + 1))
    (ρ : ℝ) (hρ : 0 < ρ) (hroom : ball c (2 * ρ) ⊆ F.domain) (bmax : ℝ) (hb : 0 < bmax)
    (sc : ℝ) (pc : Space (k + 2)) (pr : ℝ) (hpr : pr ≤ ρ / 8)
    (hsc : ‖(sc : ℂ) - c (Fin.last _)‖ ≤ ρ)
    (hpc : ∀ l : Fin k, ‖(pc (Fin.castAdd 2 l) : ℂ) - c (Fin.castAdd 1 (Fin.castAdd r l))‖ ≤ ρ)
    (hpb : |pc (Fin.natAdd k 0)| + pr ≤ bmax)
    (hX : ∀ j, ‖c (Fin.castAdd 1 (Fin.natAdd k j))‖ < 3 / 2 * ρ)
    (t z : ℂ) (η : ComplexSpace (k + 2))
    (hz : ‖z - (sc : ℂ)‖ < ρ / 2) (hη : ‖η - complexify pc‖ < pr) :
    Fin.append (Fin.append (fun _ : Fin 1 => t) (fun _ : Fin 1 => z)) η ∈
      (zBaseField (r := r) F bmax hb).domain := by
  let w := Fin.append (Fin.append (fun _ : Fin 1 => t) (fun _ : Fin 1 => z)) η
  have hB : zbB k w = η (Fin.natAdd k 0) := by
    simp [w, zbB]
  have hBnorm : ‖zbB k w‖ < bmax := by
    rw [hB]
    have hη' : ‖η (Fin.natAdd k 0) - complexify pc (Fin.natAdd k 0)‖ < pr :=
      lt_of_le_of_lt (norm_le_pi_norm (η - complexify pc) _) hη
    calc
      ‖η (Fin.natAdd k 0)‖ =
          ‖(η (Fin.natAdd k 0) - complexify pc (Fin.natAdd k 0)) +
            complexify pc (Fin.natAdd k 0)‖ := by congr 1 <;> ring
      _ ≤ ‖η (Fin.natAdd k 0) - complexify pc (Fin.natAdd k 0)‖ +
          ‖complexify pc (Fin.natAdd k 0)‖ := norm_add_le _ _
      _ < pr + |pc (Fin.natAdd k 0)| := by
        apply add_lt_add_of_lt_of_le hη'
        simp [complexify]
      _ ≤ bmax := by simpa [add_comm] using hpb
  have hArgs : zbArgs r k w =
      Fin.append (Fin.append (fun l : Fin k => η (Fin.castAdd 2 l))
        (0 : ComplexSpace r)) (fun _ : Fin 1 => z) := by
    funext idx
    refine Fin.addCases (fun m => ?_) (fun m => ?_) idx
    · refine Fin.addCases (fun l => ?_) (fun j => ?_) m
      · simp [w, zbArgs, zbEta]
      · simp [w, zbArgs, zbZ]
    · have hm : m = 0 := Subsingleton.elim _ _
      subst hm
      simp [w, zbArgs, zbZ, Fin.append, Fin.addCases]
  have hηcoord : ∀ l, ‖η (Fin.castAdd 2 l) -
      c (Fin.castAdd 1 (Fin.castAdd r l))‖ < 2 * ρ := by
    intro l
    have hη' : ‖η (Fin.castAdd 2 l) - complexify pc (Fin.castAdd 2 l)‖ < pr :=
      lt_of_le_of_lt (norm_le_pi_norm (η - complexify pc) (Fin.castAdd 2 l)) hη
    calc
      ‖η (Fin.castAdd 2 l) - c (Fin.castAdd 1 (Fin.castAdd r l))‖ ≤
          ‖η (Fin.castAdd 2 l) - complexify pc (Fin.castAdd 2 l)‖ +
            ‖complexify pc (Fin.castAdd 2 l) - c (Fin.castAdd 1 (Fin.castAdd r l))‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < pr + ρ := by
        exact add_lt_add_of_lt_of_le hη' (by
          simpa [complexify] using hpc l)
      _ < 2 * ρ := by linarith [hpr, hρ]
  have hProfCoord : ∀ j, ‖(0 : ℂ) - c (Fin.castAdd 1 (Fin.natAdd k j))‖ < 2 * ρ := by
    intro j
    rw [zero_sub, norm_neg]
    exact lt_of_lt_of_le (hX j) (by linarith)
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
      _ < ρ / 2 + ρ := add_lt_add_of_lt_of_le hz hsc'
      _ < 2 * ρ := by linarith
  change ‖zbB k w‖ < bmax ∧ zbArgs r k w ∈ F.domain
  constructor
  · exact hBnorm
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

theorem zlayer_room {r k : ℕ} (F : BoundedAnalyticField (k + r + 1)) (c : ComplexSpace (k + r + 1))
    (ρ : ℝ) (hρ : 0 < ρ) (hroom : ball c (2 * ρ) ⊆ F.domain) (κ Bmax : ℝ) (hB : 0 < Bmax)
    (sc : ℝ) (pc : Space (k + 2)) (pr : ℝ) (hpr : pr ≤ ρ / 8)
    (hsc : ‖(sc : ℂ) - c (Fin.last _)‖ ≤ ρ)
    (hpc : ∀ l : Fin k, ‖(pc (Fin.castAdd 2 l) : ℂ) - c (Fin.castAdd 1 (Fin.castAdd r l))‖ ≤ ρ)
    (hpB : |pc (Fin.natAdd k 1)| + pr ≤ Bmax)
    (hX : ∀ j, ‖c (Fin.castAdd 1 (Fin.natAdd k j))‖ < 3 / 2 * ρ)
    (t z : ℂ) (E H : ComplexSpace r) (η : ComplexSpace (k + 2))
    (hE : ‖E‖ < ρ / 4) (hH : ‖H‖ < ρ / 4)
    (hz : ‖z - (sc : ℂ)‖ < ρ / 2) (hη : ‖η - complexify pc‖ < pr) :
    Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => t) E) H)
      (fun _ : Fin 1 => z)) η ∈ (zLayerField F κ Bmax hB).domain := by
  let w := Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => t) E) H)
    (fun _ : Fin 1 => z)) η
  have hBcoord : ‖zlB r k w‖ < Bmax := by
    have hBidx : zlB r k w = η (Fin.natAdd k 1) := by simp [w, zlB]
    rw [hBidx]
    have hηidx : ‖η (Fin.natAdd k 1) - complexify pc (Fin.natAdd k 1)‖ < pr :=
      lt_of_le_of_lt (norm_le_pi_norm (η - complexify pc) _) hη
    calc
      ‖η (Fin.natAdd k 1)‖ =
          ‖(η (Fin.natAdd k 1) - complexify pc (Fin.natAdd k 1)) +
            complexify pc (Fin.natAdd k 1)‖ := by congr 1 <;> abel
      _ ≤ ‖η (Fin.natAdd k 1) - complexify pc (Fin.natAdd k 1)‖ +
          ‖complexify pc (Fin.natAdd k 1)‖ := norm_add_le _ _
      _ < pr + |pc (Fin.natAdd k 1)| := by
        exact add_lt_add_of_lt_of_le hηidx (by simp [complexify])
      _ ≤ Bmax := by linarith [hpB]
  have hArgs : zlArgs r k w =
      Fin.append (Fin.append (fun l => η (Fin.castAdd 2 l)) (fun j => E j + H j))
        (fun _ : Fin 1 => z) := by
    funext idx
    refine Fin.addCases (fun m => ?_) (fun m => ?_) idx
    · refine Fin.addCases (fun l => ?_) (fun j => ?_) m
      · simp [w, zlArgs, zlEta]
      · simp [w, zlArgs, zlE, zlH]
    · have hm : m = 0 := Subsingleton.elim _ _
      subst hm
      simp [w, zlArgs, zlZ]
  have hArgs0 : zlArgs0 r k w =
      Fin.append (Fin.append (fun l => η (Fin.castAdd 2 l)) (0 : ComplexSpace r))
        (fun _ : Fin 1 => z) := by
    funext idx
    refine Fin.addCases (fun m => ?_) (fun m => ?_) idx
    · refine Fin.addCases (fun l => ?_) (fun j => ?_) m
      · simp [w, zlArgs0, zlEta]
      · simp [w, zlArgs0]
    · have hm : m = 0 := Subsingleton.elim _ _
      subst hm
      simp [w, zlArgs0, zlZ]
  have hηcoord : ∀ l, ‖η (Fin.castAdd 2 l) -
      c (Fin.castAdd 1 (Fin.castAdd r l))‖ < 2 * ρ := by
    intro l
    have hη' : ‖η (Fin.castAdd 2 l) - complexify pc (Fin.castAdd 2 l)‖ < pr :=
      lt_of_le_of_lt (norm_le_pi_norm (η - complexify pc) _) hη
    calc
      ‖η (Fin.castAdd 2 l) - c (Fin.castAdd 1 (Fin.castAdd r l))‖ ≤
          ‖η (Fin.castAdd 2 l) - complexify pc (Fin.castAdd 2 l)‖ +
            ‖complexify pc (Fin.castAdd 2 l) - c (Fin.castAdd 1 (Fin.castAdd r l))‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < pr + ρ := by
        exact add_lt_add_of_lt_of_le hη' (by simpa [complexify] using hpc l)
      _ < 2 * ρ := by linarith [hpr]
  have hProfCoord : ∀ j, ‖(E j + H j) -
      c (Fin.castAdd 1 (Fin.natAdd k j))‖ < 2 * ρ := by
    intro j
    calc
      ‖(E j + H j) - c (Fin.castAdd 1 (Fin.natAdd k j))‖ ≤
          ‖E j + H j‖ + ‖c (Fin.castAdd 1 (Fin.natAdd k j))‖ := norm_sub_le _ _
      _ ≤ (‖E j‖ + ‖H j‖) + ‖c (Fin.castAdd 1 (Fin.natAdd k j))‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ < ρ / 4 + ρ / 4 + 3 / 2 * ρ := by
        have hEj : ‖E j‖ < ρ / 4 := lt_of_le_of_lt (norm_le_pi_norm E j) hE
        have hHj : ‖H j‖ < ρ / 4 := lt_of_le_of_lt (norm_le_pi_norm H j) hH
        exact add_lt_add (add_lt_add hEj hHj) (hX j)
      _ ≤ 2 * ρ := by linarith
  have hProf0Coord : ∀ j, ‖(0 : ℂ) -
      c (Fin.castAdd 1 (Fin.natAdd k j))‖ < 2 * ρ := by
    intro j
    calc
      ‖(0 : ℂ) - c (Fin.castAdd 1 (Fin.natAdd k j))‖ =
          ‖c (Fin.castAdd 1 (Fin.natAdd k j))‖ := by simp
      _ < 3 / 2 * ρ := hX j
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
      _ < ρ / 2 + ρ := add_lt_add_of_lt_of_le hz hsc'
      _ < 2 * ρ := by linarith
  have hArgsMem : zlArgs r k w ∈ F.domain := by
    rw [hArgs]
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
  have hArgs0Mem : zlArgs0 r k w ∈ F.domain := by
    rw [hArgs0]
    apply hroom
    rw [Metric.mem_ball, dist_eq_norm]
    apply (pi_norm_lt_iff (by positivity)).mpr
    intro idx
    refine Fin.addCases (fun m => ?_) (fun m => ?_) idx
    · refine Fin.addCases (fun l => ?_) (fun j => ?_) m
      · simpa using hηcoord l
      · simpa using hProf0Coord j
    · have hm : m = 0 := Subsingleton.elim _ _
      subst hm
      simpa only [Pi.sub_apply, Fin.append_right] using hStateCoord
  change (‖zlB r k w‖ < Bmax ∧ zlArgs r k w ∈ F.domain) ∧
    zlArgs0 r k w ∈ F.domain
  exact ⟨⟨hBcoord, hArgsMem⟩, hArgs0Mem⟩

end Hilbert16.BoxKernels
