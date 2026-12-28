import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.BoxKernels.DampedMixed.Passage
import Hilbert16.TerminalAnnuli.LayerMargins
import Hilbert16.TerminalAnnuli.LitExpr
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedDomain
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.ShortTower
/-!
# Admission margins of damped mixed rooms as terminal expressions

The admitted set of a damped room is cut out by finitely many strict
inequalities linear in the coordinates of a larger system: both clocks, the
rate forms `intercept · L + slope · W`, the fast forms, and pairs of
inequalities for the amplitude, input and parameter boxes.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter
open scoped Topology

variable {S : MixedSpec} {Dm c : ℕ} {Qc : Fin c → PrimitiveCall Dm}

/-- Indices of the damped room margins. -/
abbrev DRoomIdx (S : MixedSpec) : Type :=
  Bool ⊕ Fin S.left.count ⊕ Fin S.right.count ⊕ {j // j ∈ S.left.fast} ⊕
    {j // j ∈ S.right.fast} ⊕ (Fin S.left.count × Bool) ⊕ (Fin S.right.count × Bool) ⊕ Bool ⊕
      (Fin S.ordinaryDimension × Bool)

variable (f : Fin (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) → Fin Dm)
variable (M : DampedRoom S)

def drL : TerminalExpression Qc := .coordinate (f (Fin.castAdd _ 0))
def drW : TerminalExpression Qc := .coordinate (f (Fin.natAdd 1 (Fin.castAdd _ 0)))
def drE (j : Fin S.left.count) : TerminalExpression Qc :=
  .coordinate (f (Fin.natAdd 1 (Fin.natAdd 1 (Fin.castAdd _ j))))
def drH (j : Fin S.right.count) : TerminalExpression Qc :=
  .coordinate (f (Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd _ (Fin.castAdd _ j)))))
def drZ : TerminalExpression Qc :=
  .coordinate (f (Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd _ (Fin.natAdd _ (Fin.castAdd _ 0))))))
def drP (s : Fin S.ordinaryDimension) : TerminalExpression Qc :=
  .coordinate (f (Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd 1 s))))))

/-- The rate form `intercept · L + slope · W` minus `thr · L`. -/
def drRate (a b thr : ℝ) : TerminalExpression Qc :=
  .add (.mul (.constant (a - thr)) (drL f)) (.mul (.constant b) (drW f))

/-- The admission margins of a damped room. -/
def droomM : DRoomIdx S → TerminalExpression Qc
  | .inl true => drL f
  | .inl false => drW f
  | .inr (.inl j) => drRate f (S.left.intercept j) (S.left.slope j) 0
  | .inr (.inr (.inl j)) => drRate f (S.right.intercept j) (S.right.slope j) 0
  | .inr (.inr (.inr (.inl j))) =>
      drRate f (S.left.intercept j.1) (S.left.slope j.1) (S.fastLower / 2)
  | .inr (.inr (.inr (.inr (.inl j)))) =>
      drRate f (S.right.intercept j.1) (S.right.slope j.1) (S.fastLower / 2)
  | .inr (.inr (.inr (.inr (.inr (.inl (j, b)))))) => lrPair M.amp (drE f j) b
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (j, b))))))) => lrPair M.amp (drH f j) b
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl b))))))) =>
      lrPair M.inRad (.add (drZ f) (.constant (-S.stateCenter))) b
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (s, b)))))))) =>
      lrPair M.pSlack (.add (drP f s) (.constant (-S.parameterCenter s))) b

theorem droomM_regular (z : Space Dm) (ι : DRoomIdx S) :
    (droomM (Qc := Qc) f M ι).RegularAt z := by
  rcases ι with (_ | _) | j | j | j | j | ⟨j, _ | _⟩ | ⟨j, _ | _⟩ | (_ | _) | ⟨s, _ | _⟩ <;>
    simp [droomM, lrPair, drRate, drL, drW, drE, drH, drZ, drP, TerminalExpression.RegularAt]

theorem droomM_cont (ι : DRoomIdx S) : Continuous (droomM (Qc := Qc) f M ι).eval := by
  have hL : LitOn Qc univ (droomM (Qc := Qc) f M ι).eval :=
    ⟨droomM f M ι, fun z _ => ⟨droomM_regular f M z ι, rfl⟩⟩
  exact continuousOn_univ.mp ((LitOn.analyticOn hL isOpen_univ).continuousOn)

/-- The margins are positive exactly at admitted arguments. -/
theorem droomM_iff (hdamp : S.damped = true) (z : Space Dm) :
    (∀ ι, 0 < (droomM (Qc := Qc) f M ι).eval z) ↔ (fun q => z (f q)) ∈ M.domain := by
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
  have hrate : ∀ (a b thr : ℝ), (drRate (Qc := Qc) f a b thr).eval z =
      a * mixedLength _ _ _ x + b * mixedSlope _ _ _ x - thr * mixedLength _ _ _ x := by
    intro a b thr
    simp only [drRate, drL, drW, TerminalExpression.eval, eL, eW]
    ring
  have hpair : ∀ (rr : ℝ) (t : TerminalExpression Qc), (∀ bb, 0 < (lrPair rr t bb).eval z) ↔
      |t.eval z| < rr := fun rr t => lrPair_iff rr t z
  rw [M.domain_iff hdamp 0 x]
  constructor
  · intro h
    have hL : 0 < mixedLength _ _ _ x := by rw [eL]; exact h (.inl true)
    have hW : 0 < mixedSlope _ _ _ x := by rw [eW]; exact h (.inl false)
    refine ⟨hL, hW, fun hd => absurd (hdamp.symm.trans hd) (by decide), fun j => ?_, fun j => ?_,
      fun j hj => ?_, fun j hj => ?_, ?_, ?_, ?_, ?_⟩
    · have h1 := h (.inr (.inl j))
      simp only [droomM] at h1
      rw [hrate] at h1
      exact (mixed_rate_pos_iff _ _ _ hL j).mpr (by linarith)
    · have h1 := h (.inr (.inr (.inl j)))
      simp only [droomM] at h1
      rw [hrate] at h1
      exact (mixed_rate_pos_iff _ _ _ hL j).mpr (by linarith)
    · have h1 := h (.inr (.inr (.inr (.inl ⟨j, hj⟩))))
      simp only [droomM] at h1
      rw [hrate] at h1
      exact (mixed_rate_lower_iff _ _ _ _ hL j).mpr (by linarith)
    · have h1 := h (.inr (.inr (.inr (.inr (.inl ⟨j, hj⟩)))))
      simp only [droomM] at h1
      rw [hrate] at h1
      exact (mixed_rate_lower_iff _ _ _ _ hL j).mpr (by linarith)
    · rw [pi_norm_lt_iff hamp]
      intro j
      rw [Real.norm_eq_abs, eE]
      exact (hpair _ _).mp fun b => h (.inr (.inr (.inr (.inr (.inr (.inl (j, b)))))))
    · rw [pi_norm_lt_iff hamp]
      intro j
      rw [Real.norm_eq_abs, eH]
      exact (hpair _ _).mp fun b => h (.inr (.inr (.inr (.inr (.inr (.inr (.inl (j, b))))))))
    · have h1 := (hpair _ _).mp fun b => h (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl b))))))))
      simp only [drZ, TerminalExpression.eval, ← sub_eq_add_neg] at h1
      rw [eZ]; exact h1
    · rw [pi_norm_lt_iff hpS]
      intro s
      have h1 := (hpair _ _).mp fun b =>
        h (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (s, b)))))))))
      simp only [drP, TerminalExpression.eval, ← sub_eq_add_neg] at h1
      rw [Real.norm_eq_abs, Pi.sub_apply, eP]; exact h1
  · rintro ⟨hL, hW, -, hrL, hrR, hfL, hfR, hE, hD, hz, hη⟩ ι
    rcases ι with (_ | _) | j | j | j | j | ⟨j, b⟩ | ⟨j, b⟩ | b | ⟨s, b⟩
    · rw [eW] at hW; exact hW
    · rw [eL] at hL; exact hL
    · simp only [droomM]; rw [hrate]
      have := (mixed_rate_pos_iff _ _ _ hL j).mp (hrL j); linarith
    · simp only [droomM]; rw [hrate]
      have := (mixed_rate_pos_iff _ _ _ hL j).mp (hrR j); linarith
    · simp only [droomM]; rw [hrate]
      have := (mixed_rate_lower_iff _ _ _ _ hL j.1).mp (hfL j.1 j.2); linarith
    · simp only [droomM]; rw [hrate]
      have := (mixed_rate_lower_iff _ _ _ _ hL j.1).mp (hfR j.1 j.2); linarith
    · have h1 := (pi_norm_lt_iff hamp).mp hE j
      rw [Real.norm_eq_abs, eE] at h1
      exact (hpair _ _).mpr h1 b
    · have h1 := (pi_norm_lt_iff hamp).mp hD j
      rw [Real.norm_eq_abs, eH] at h1
      exact (hpair _ _).mpr h1 b
    · refine (hpair _ _).mpr ?_ b
      simp only [drZ, TerminalExpression.eval, ← sub_eq_add_neg]
      rw [← eZ]; exact hz
    · refine (hpair _ _).mpr ?_ b
      simp only [drP, TerminalExpression.eval, ← sub_eq_add_neg]
      have h1 := (pi_norm_lt_iff hpS).mp hη s
      rw [Real.norm_eq_abs, Pi.sub_apply, eP] at h1
      exact h1

end Hilbert16.BoxKernels
