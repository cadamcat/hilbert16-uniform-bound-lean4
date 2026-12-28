import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.LitExpr
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedDomain
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-!
# Admission margins of mixed rooms

The admitted set of a mixed room is cut out by finitely many strict
polynomial inequalities in the six argument blocks. When the arguments are
coordinates of a larger system, these inequalities are finite terminal
expressions, regular and continuous everywhere.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {S : MixedSpec} {Dm c : ℕ} {Qc : Fin c → PrimitiveCall Dm}

/-- The index of the admission margins. -/
abbrev RoomIdx (S : MixedSpec) : Type :=
  Unit ⊕ Unit ⊕ Unit ⊕ Fin S.left.count ⊕ Fin S.right.count ⊕ {j // j ∈ S.left.fast} ⊕
    {j // j ∈ S.right.fast} ⊕ Fin S.left.count ⊕ Fin S.left.count ⊕ Fin S.right.count ⊕
    Fin S.right.count ⊕ Unit ⊕ Unit ⊕ Fin S.ordinaryDimension ⊕ Fin S.ordinaryDimension

variable (f : Fin (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) → Fin Dm)
variable (M : MixedRoom S)

def rL : TerminalExpression Qc := .coordinate (f (Fin.castAdd _ 0))
def rW : TerminalExpression Qc := .coordinate (f (Fin.natAdd 1 (Fin.castAdd _ 0)))
def rE (j : Fin S.left.count) : TerminalExpression Qc :=
  .coordinate (f (Fin.natAdd 1 (Fin.natAdd 1 (Fin.castAdd _ j))))
def rH (j : Fin S.right.count) : TerminalExpression Qc :=
  .coordinate (f (Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd _ (Fin.castAdd _ j)))))
def rZ : TerminalExpression Qc :=
  .coordinate (f (Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd _ (Fin.natAdd _ (Fin.castAdd _ 0))))))
def rP (s : Fin S.ordinaryDimension) : TerminalExpression Qc :=
  .coordinate (f (Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd 1 s))))))

/-- A rate combination of the length and slope. -/
def rRate (a b : ℝ) : TerminalExpression Qc :=
  .add (.mul (.constant a) (rL f)) (.mul (.constant b) (rW f))

/-- The admission margins of a room. -/
def roomM : RoomIdx S → TerminalExpression Qc
  | .inl _ => rL f
  | .inr (.inl _) => rW f
  | .inr (.inr (.inl _)) => .add (.mul (.constant M.maxSlope) (rL f)) (.mul (.constant (-1)) (rW f))
  | .inr (.inr (.inr (.inl j))) => rRate f (S.left.intercept j) (S.left.slope j)
  | .inr (.inr (.inr (.inr (.inl j)))) => rRate f (S.right.intercept j) (S.right.slope j)
  | .inr (.inr (.inr (.inr (.inr (.inl j))))) =>
      .add (rRate f (S.left.intercept j.1) (S.left.slope j.1))
        (.mul (.constant (-(S.fastLower / 2))) (rL f))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl j)))))) =>
      .add (rRate f (S.right.intercept j.1) (S.right.slope j.1))
        (.mul (.constant (-(S.fastLower / 2))) (rL f))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl j))))))) =>
      .add (.constant M.amp) (.mul (.constant (-1)) (rE f j))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl j)))))))) =>
      .add (.constant M.amp) (rE f j)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl j))))))))) =>
      .add (.constant M.amp) (.mul (.constant (-1)) (rH f j))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl j)))))))))) =>
      .add (.constant M.amp) (rH f j)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _))))))))))) =>
      .add (.constant M.inRad) (.mul (.constant (-1)) (.add (rZ f) (.constant (-S.stateCenter))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _)))))))))))) =>
      .add (.constant M.inRad) (.add (rZ f) (.constant (-S.stateCenter)))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl s))))))))))))) =>
      .add (.constant M.pSlack) (.mul (.constant (-1)) (.add (rP f s) (.constant (-S.parameterCenter s))))
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr s))))))))))))) =>
      .add (.constant M.pSlack) (.add (rP f s) (.constant (-S.parameterCenter s)))

theorem roomM_regular (z : Space Dm) (ι : RoomIdx S) : (roomM (Qc := Qc) f M ι).RegularAt z := by
  rcases ι with _ | _ | _ | j | j | j | j | j | j | j | j | _ | _ | s | s <;>
    simp [roomM, rL, rW, rE, rH, rZ, rP, rRate, TerminalExpression.RegularAt]

theorem roomM_cont (ι : RoomIdx S) : Continuous (roomM (Qc := Qc) f M ι).eval := by
  have hL : LitOn Qc univ (roomM (Qc := Qc) f M ι).eval :=
    ⟨roomM f M ι, fun z _ => ⟨roomM_regular f M z ι, rfl⟩⟩
  exact continuousOn_univ.mp ((LitOn.analyticOn hL isOpen_univ).continuousOn)

theorem pair_iff_abs {t r : ℝ} : (0 < r + -1 * t ∧ 0 < r + t) ↔ |t| < r := by
  rw [abs_lt]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

/-- The margins are positive exactly at admitted arguments. -/
theorem roomM_iff (z : Space Dm) :
    (∀ ι, 0 < (roomM (Qc := Qc) f M ι).eval z) ↔ (fun q => z (f q)) ∈ M.domain := by
  have hamp := M.amp_pos
  have hpS := M.pSlack_pos
  set x : MixedPoint S := fun q => z (f q) with hx
  have eL : mixedLength _ _ _ x = z (f (Fin.castAdd _ 0)) := rfl
  have eW : mixedSlope _ _ _ x = z (f (Fin.natAdd 1 (Fin.castAdd _ 0))) := rfl
  have eE : ∀ j, mixedLeft _ _ _ x j = z (f (Fin.natAdd 1 (Fin.natAdd 1 (Fin.castAdd _ j)))) :=
    fun j => rfl
  have eH : ∀ j, mixedRight _ _ _ x j =
      z (f (Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd _ (Fin.castAdd _ j))))) := fun j => rfl
  have eZ : mixedInput _ _ _ x =
      z (f (Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd _ (Fin.natAdd _ (Fin.castAdd _ 0)))))) := rfl
  have eP : ∀ s, mixedParam _ _ _ x s =
      z (f (Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd 1 s)))))) :=
    fun s => rfl
  have hnE : ‖mixedLeft _ _ _ x‖ < M.amp ↔ ∀ j, |mixedLeft _ _ _ x j| < M.amp := by
    rw [pi_norm_lt_iff hamp]
    simp only [Real.norm_eq_abs]
  have hnH : ‖mixedRight _ _ _ x‖ < M.amp ↔ ∀ j, |mixedRight _ _ _ x j| < M.amp := by
    rw [pi_norm_lt_iff hamp]
    simp only [Real.norm_eq_abs]
  have hnP : ‖mixedParam _ _ _ x - S.parameterCenter‖ < M.pSlack ↔
      ∀ s, |mixedParam _ _ _ x s - S.parameterCenter s| < M.pSlack := by
    rw [pi_norm_lt_iff hpS]
    simp only [Real.norm_eq_abs, Pi.sub_apply]
  rw [MixedRoom.domain]
  constructor
  · intro h
    have g : ∀ ι, 0 < (roomM (Qc := Qc) f M ι).eval z := h
    refine ⟨g (.inl ()), g (.inr (.inl ())), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := g (.inr (.inr (.inl ())))
      simp only [roomM, rL, rW, rE, rH, rZ, rP, rRate, TerminalExpression.eval] at this
      show mixedSlope _ _ _ x < M.maxSlope * mixedLength _ _ _ x
      rw [eL, eW]
      linarith
    · exact mem_iInter.mpr fun j => g (.inr (.inr (.inr (.inl j))))
    · exact mem_iInter.mpr fun j => g (.inr (.inr (.inr (.inr (.inl j)))))
    · refine mem_iInter₂.mpr fun j hj => ?_
      have := g (.inr (.inr (.inr (.inr (.inr (.inl ⟨j, hj⟩))))))
      simp only [roomM, rL, rW, rE, rH, rZ, rP, rRate, TerminalExpression.eval] at this
      show S.fastLower / 2 * mixedLength _ _ _ x < _
      rw [eL, eW]
      linarith
    · refine mem_iInter₂.mpr fun j hj => ?_
      have := g (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨j, hj⟩)))))))
      simp only [roomM, rL, rW, rE, rH, rZ, rP, rRate, TerminalExpression.eval] at this
      show S.fastLower / 2 * mixedLength _ _ _ x < _
      rw [eL, eW]
      linarith
    · show ‖mixedLeft _ _ _ x‖ < M.amp
      refine hnE.mpr fun j => ?_
      rw [eE]
      have h1 := g (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl j))))))))
      have h2 := g (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl j)))))))))
      simp only [roomM, rE, TerminalExpression.eval] at h1 h2
      exact pair_iff_abs.mp ⟨h1, h2⟩
    · show ‖mixedRight _ _ _ x‖ < M.amp
      refine hnH.mpr fun j => ?_
      rw [eH]
      have h1 := g (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl j))))))))))
      have h2 := g (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl j)))))))))))
      simp only [roomM, rH, TerminalExpression.eval] at h1 h2
      exact pair_iff_abs.mp ⟨h1, h2⟩
    · show |mixedInput _ _ _ x - S.stateCenter| < M.inRad
      rw [eZ]
      have h1 := g (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))))))
      have h2 := g (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ())))))))))))))
      simp only [roomM, rZ, TerminalExpression.eval, ← sub_eq_add_neg] at h1 h2
      exact pair_iff_abs.mp ⟨h1, h2⟩
    · show ‖mixedParam _ _ _ x - S.parameterCenter‖ < M.pSlack
      refine hnP.mpr fun s => ?_
      rw [eP]
      have h1 := g (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl s))))))))))))))
      have h2 := g (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (s)))))))))))))))
      simp only [roomM, rP, TerminalExpression.eval, ← sub_eq_add_neg] at h1 h2
      exact pair_iff_abs.mp ⟨h1, h2⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, hE, hH, hZ, hP⟩
    have h2' : mixedSlope _ _ _ x < M.maxSlope * mixedLength _ _ _ x := h2
    have hE' := hnE.mp hE
    have hH' := hnH.mp hH
    have hP' := hnP.mp hP
    have hZ' : |mixedInput _ _ _ x - S.stateCenter| < M.inRad := hZ
    rw [eL, eW] at h2'
    rw [eZ] at hZ'
    intro ι
    rcases ι with _ | _ | _ | j | j | j | j | j | j | j | j | _ | _ | s | s
    all_goals simp only [roomM, rL, rW, rE, rH, rZ, rP, rRate, TerminalExpression.eval]
    · exact h0
    · exact h1
    · linarith
    · exact mem_iInter.mp h3 j
    · exact mem_iInter.mp h4 j
    · have := mem_iInter₂.mp h5 j.1 j.2
      have e : S.fastLower / 2 * mixedLength _ _ _ x < (S.left.intercept j.1 : ℝ) *
          mixedLength _ _ _ x + (S.left.slope j.1 : ℝ) * mixedSlope _ _ _ x := this
      rw [eL, eW] at e
      linarith
    · have := mem_iInter₂.mp h6 j.1 j.2
      have e : S.fastLower / 2 * mixedLength _ _ _ x < (S.right.intercept j.1 : ℝ) *
          mixedLength _ _ _ x + (S.right.slope j.1 : ℝ) * mixedSlope _ _ _ x := this
      rw [eL, eW] at e
      linarith
    · have := hE' j; rw [eE] at this; exact (pair_iff_abs.mpr this).1
    · have := hE' j; rw [eE] at this; exact (pair_iff_abs.mpr this).2
    · have := hH' j; rw [eH] at this; exact (pair_iff_abs.mpr this).1
    · have := hH' j; rw [eH] at this; exact (pair_iff_abs.mpr this).2
    · rw [← sub_eq_add_neg]; exact (pair_iff_abs.mpr hZ').1
    · rw [← sub_eq_add_neg]; exact (pair_iff_abs.mpr hZ').2
    · have := hP' s; rw [eP] at this; rw [← sub_eq_add_neg]; exact (pair_iff_abs.mpr this).1
    · have := hP' s; rw [eP] at this; rw [← sub_eq_add_neg]; exact (pair_iff_abs.mpr this).2

end Hilbert16.TerminalAnnuli
