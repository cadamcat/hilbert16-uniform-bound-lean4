import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.LitExpr
import Hilbert16.TerminalAnnuli.RoomMargins
/-!
# Admission margins of one-rate layer rooms

The admitted set of a layer room is cut out by finitely many strict
polynomial inequalities in the five argument blocks. When the arguments are
coordinates of a larger system, these inequalities are finite terminal
expressions, regular and continuous everywhere.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {S : LayerSpec} {Dm c : ℕ} {Qc : Fin c → PrimitiveCall Dm}

/-- The index of the admission margins. -/
abbrev LRoomIdx (S : LayerSpec) : Type :=
  Unit ⊕ (Fin S.left.count × Bool) ⊕ (Fin S.right.count × Bool) ⊕ Bool ⊕
    (Fin S.ordinaryDimension × Bool)

variable (f : Fin (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension)))) → Fin Dm)
variable (M : LayerRoom S)

def lrQ : TerminalExpression Qc := .coordinate (f (Fin.castAdd _ 0))
def lrE (j : Fin S.left.count) : TerminalExpression Qc :=
  .coordinate (f (Fin.natAdd 1 (Fin.castAdd _ j)))
def lrH (j : Fin S.right.count) : TerminalExpression Qc :=
  .coordinate (f (Fin.natAdd 1 (Fin.natAdd _ (Fin.castAdd _ j))))
def lrZ : TerminalExpression Qc :=
  .coordinate (f (Fin.natAdd 1 (Fin.natAdd _ (Fin.natAdd _ (Fin.castAdd _ 0)))))
def lrP (s : Fin S.ordinaryDimension) : TerminalExpression Qc :=
  .coordinate (f (Fin.natAdd 1 (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd 1 s)))))

/-- A signed pair margin `r ∓ t`. -/
def lrPair (r : ℝ) (t : TerminalExpression Qc) : Bool → TerminalExpression Qc
  | true => .add (.constant r) (.mul (.constant (-1)) t)
  | false => .add (.constant r) t

/-- The admission margins of a layer room. -/
def lroomM : LRoomIdx S → TerminalExpression Qc
  | .inl _ => .add (lrQ f) (.constant (-M.thr))
  | .inr (.inl (j, b)) => lrPair M.amp (lrE f j) b
  | .inr (.inr (.inl (j, b))) => lrPair M.amp (lrH f j) b
  | .inr (.inr (.inr (.inl b))) => lrPair M.inRad (.add (lrZ f) (.constant (-S.base.stateCenter))) b
  | .inr (.inr (.inr (.inr (s, b)))) =>
      lrPair M.pSlack (.add (lrP f s) (.constant (-S.base.parameterCenter s))) b

theorem lroomM_regular (z : Space Dm) (ι : LRoomIdx S) : (lroomM (Qc := Qc) f M ι).RegularAt z := by
  rcases ι with _ | ⟨j, _ | _⟩ | ⟨j, _ | _⟩ | (_ | _) | ⟨s, _ | _⟩ <;>
    simp [lroomM, lrPair, lrQ, lrE, lrH, lrZ, lrP, TerminalExpression.RegularAt]

theorem lroomM_cont (ι : LRoomIdx S) : Continuous (lroomM (Qc := Qc) f M ι).eval := by
  have hL : LitOn Qc univ (lroomM (Qc := Qc) f M ι).eval :=
    ⟨lroomM f M ι, fun z _ => ⟨lroomM_regular f M z ι, rfl⟩⟩
  exact continuousOn_univ.mp ((LitOn.analyticOn hL isOpen_univ).continuousOn)

theorem lrPair_iff (r : ℝ) (t : TerminalExpression Qc) (z : Space Dm) :
    (∀ b, 0 < (lrPair r t b).eval z) ↔ |t.eval z| < r := by
  rw [← pair_iff_abs]
  constructor
  · intro h
    have h1 := h true
    have h2 := h false
    simp only [lrPair, TerminalExpression.eval] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩ b
    rcases b with _ | _ <;> simp only [lrPair, TerminalExpression.eval] <;> assumption

/-- The margins are positive exactly at admitted arguments. -/
theorem lroomM_iff (z : Space Dm) :
    (∀ ι, 0 < (lroomM (Qc := Qc) f M ι).eval z) ↔ (fun q => z (f q)) ∈ M.domain := by
  have hamp := M.amp_pos
  have hpS := M.pSlack_pos
  set x : LayerPoint S := fun q => z (f q) with hx
  have eQ : layerRate _ _ _ x = z (f (Fin.castAdd _ 0)) := rfl
  have eE : ∀ j, layerLeft _ _ _ x j = z (f (Fin.natAdd 1 (Fin.castAdd _ j))) := fun j => rfl
  have eH : ∀ j, layerRight _ _ _ x j =
      z (f (Fin.natAdd 1 (Fin.natAdd _ (Fin.castAdd _ j)))) := fun j => rfl
  have eZ : layerInput _ _ _ x =
      z (f (Fin.natAdd 1 (Fin.natAdd _ (Fin.natAdd _ (Fin.castAdd _ 0))))) := rfl
  have eP : ∀ s, layerParam _ _ _ x s =
      z (f (Fin.natAdd 1 (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd 1 s))))) := fun s => rfl
  have hnE : ‖layerLeft _ _ _ x‖ < M.amp ↔ ∀ j, |layerLeft _ _ _ x j| < M.amp := by
    rw [pi_norm_lt_iff hamp]
    simp only [Real.norm_eq_abs]
  have hnH : ‖layerRight _ _ _ x‖ < M.amp ↔ ∀ j, |layerRight _ _ _ x j| < M.amp := by
    rw [pi_norm_lt_iff hamp]
    simp only [Real.norm_eq_abs]
  have hnP : ‖layerParam _ _ _ x - S.base.parameterCenter‖ < M.pSlack ↔
      ∀ s, |layerParam _ _ _ x s - S.base.parameterCenter s| < M.pSlack := by
    rw [pi_norm_lt_iff hpS]
    simp only [Real.norm_eq_abs, Pi.sub_apply]
  have hE : ∀ j, (∀ b, 0 < (lroomM (Qc := Qc) f M (.inr (.inl (j, b)))).eval z) ↔
      |layerLeft _ _ _ x j| < M.amp := fun j => by
    rw [eE]; exact lrPair_iff _ _ z
  have hH : ∀ j, (∀ b, 0 < (lroomM (Qc := Qc) f M (.inr (.inr (.inl (j, b))))).eval z) ↔
      |layerRight _ _ _ x j| < M.amp := fun j => by
    rw [eH]; exact lrPair_iff _ _ z
  have hZ : (∀ b, 0 < (lroomM (Qc := Qc) f M (.inr (.inr (.inr (.inl b))))).eval z) ↔
      |layerInput _ _ _ x - S.base.stateCenter| < M.inRad := by
    rw [eZ]
    refine (lrPair_iff (Qc := Qc) M.inRad (.add (lrZ f) (.constant (-S.base.stateCenter))) z).trans ?_
    simp only [lrZ, TerminalExpression.eval, ← sub_eq_add_neg]
  have hP : ∀ s, (∀ b, 0 < (lroomM (Qc := Qc) f M (.inr (.inr (.inr (.inr (s, b)))))).eval z) ↔
      |layerParam _ _ _ x s - S.base.parameterCenter s| < M.pSlack := fun s => by
    rw [eP]
    refine (lrPair_iff (Qc := Qc) M.pSlack (.add (lrP f s) (.constant (-S.base.parameterCenter s)))
      z).trans ?_
    simp only [lrP, TerminalExpression.eval, ← sub_eq_add_neg]
  have hQ : 0 < (lroomM (Qc := Qc) f M (.inl ())).eval z ↔ M.thr < layerRate _ _ _ x := by
    rw [eQ]
    simp only [lroomM, lrQ, TerminalExpression.eval]
    constructor <;> intro h <;> linarith
  rw [LayerRoom.domain]
  constructor
  · intro h
    refine ⟨hQ.mp (h _), hnE.mpr fun j => (hE j).mp fun b => h _,
      hnH.mpr fun j => (hH j).mp fun b => h _, hZ.mp fun b => h _,
      hnP.mpr fun s => (hP s).mp fun b => h _⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩ ι
    rcases ι with _ | ⟨j, b⟩ | ⟨j, b⟩ | b | ⟨s, b⟩
    · exact hQ.mpr h0
    · exact (hE j).mpr (hnE.mp h1 j) b
    · exact (hH j).mpr (hnH.mp h2 j) b
    · exact hZ.mpr h3 b
    · exact (hP s).mpr (hnP.mp h4 s) b

#print axioms lroomM_iff

end Hilbert16.TerminalAnnuli
