import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.Family
import Hilbert16.PowerAnnuli.LayerLarge.FieldDefs
import Hilbert16.PowerAnnuli.LayerLarge.Point
import Hilbert16.PowerAnnuli.LayerLarge.RoomDefs
import Hilbert16.PowerAnnuli.LayerLarge.Spec
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-!
# Library rooms of residual layer specs

Every zero-base layer spec carries a room above the library threshold with a
retestable library; finitely many realized centers of a residual layer room
carry such rooms for both signs and both orientations, whose input and
parameter slacks cover the compact set of realized centers.
Source: 10-terminal.tex:519-530; 07-regular.tex:24-40.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (sgnB)

variable {k r : ℕ}

/-- Every zero-base layer spec carries a library room above the library
threshold. -/
theorem ly_room_lib (S : LayerSpec) (hS : ∀ w, S.base.field.realValue w = 0) :
    ∃ (M : LayerRoom S) (hthr : 0 < M.thr), 1 < M.thr ∧
      Nonempty (RetestablePrimitiveLibrary (.layer S (M.certificate hthr))) := by
  obtain ⟨θ, a', i', p', hθ, ha, hi, hp, hlib⟩ := layer_room_library S
  have hsR : (0 : ℝ) < S.base.stateRadius / 2 := half_pos S.base.stateRadius_positive
  have hpR : (0 : ℝ) < S.base.parameterRadius / 2 := half_pos S.base.parameterRadius_positive
  obtain ⟨M, hMt, hMa, hMi, hMp⟩ := LayerRoom.exists_le S hS θ a'
    (min i' (S.base.stateRadius / 2)) (min p' (S.base.parameterRadius / 2)) (by linarith) ha
    (lt_min hi hsR) (lt_of_le_of_lt (min_le_right _ _) (half_lt_self S.base.stateRadius_positive))
    (lt_min hp hpR)
    (lt_of_le_of_lt (min_le_right _ _) (half_lt_self S.base.parameterRadius_positive))
  have hthr : 0 < M.thr := by rw [hMt]; linarith
  refine ⟨M, hthr, by rw [hMt]; exact hθ, ?_⟩
  exact hlib M hthr (le_of_eq hMt.symm) hMa (by rw [hMi]; exact min_le_left _ _)
    (by rw [hMp]; exact min_le_left _ _)

variable {f : ComplexSpace (k + r + 1) → ℂ} {a b : Fin r → ℚ} {ω₀ : Space k} {K : LyConst}

/-- Finitely many library rooms over the realized centers of a residual layer
room, for both signs `κ` and both orientations `σ` (side sign `κ σ`). -/
structure LyCenters (W : LyRoom f a b ω₀ K) (D : ℕ) where
  count : ℕ
  c : Fin count → ℝ × Space (lyDim k r)
  hc : ∀ m, c m ∈ W.centerSet
  R : ∀ m (κ σ : Bool), LayerRoom (W.spec (sgnB κ * sgnB σ) σ D (c m) (hc m))
  thr_pos : ∀ m κ σ, 0 < (R m κ σ).thr
  lib : ∀ m κ σ, RetestablePrimitiveLibrary (.layer _ ((R m κ σ).certificate (thr_pos m κ σ)))
  cover : ∀ c' ∈ W.centerSet, ∃ m, ∀ κ σ, |c'.1 - (c m).1| < (R m κ σ).inRad ∧
    ‖c'.2 - (c m).2‖ < (R m κ σ).pSlack

end Hilbert16.PowerAnnuli
