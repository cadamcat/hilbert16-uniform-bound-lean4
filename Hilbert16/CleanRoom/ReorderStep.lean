import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftStart
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.MoveSteps
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Transport
/-! # Moving the fresh transverse input first -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Read the last coordinate first and shift all others up. -/
def rotateFirst (n : ℕ) : Space (n + 1) ≃L[ℝ] Space (n + 1) :=
  (LinearEquiv.funCongrLeft ℝ ℝ (finRotate (n + 1))).toContinuousLinearEquiv

theorem rotateFirst_apply (n : ℕ) (x : Space (n + 1)) (i : Fin (n + 1)) :
    rotateFirst n x i = x (finRotate (n + 1) i) := by
  simp [rotateFirst, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]

theorem rotateFirst_castSucc (n : ℕ) (x : Space (n + 1)) (i : Fin n) :
    rotateFirst n x (Fin.castSucc i) = x (Fin.succ i) := by
  rw [rotateFirst_apply]
  congr 1
  apply Fin.ext
  rw [coe_finRotate_of_ne_last (Fin.castSucc_ne_last i)]
  simp

theorem rotateFirst_last (n : ℕ) (x : Space (n + 1)) : rotateFirst n x (Fin.last n) = x 0 := by
  rw [rotateFirst_apply, finRotate_last]

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace StageHistory

variable {Tag : Type} {M K D n : ℕ} {G : FlagSignature M K} {b : Space n} {u : Space 1}
  {Y : Fin (D + 1) → RealPacketField Tag G (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

/-- After a thickness change the fresh input is moved first by one
affine change along all anchors.
Source: `05-elimination.tex:254–262`. -/
theorem reorder_step (calculus : Packages.FormulaPacketClosure source) :
    ∃ (Y' : Fin (D + 1) → RealPacketField Tag G (n + 1) (Fin.cons (u 0) b : Space (n + 1)))
      (B' : PacketRegimeWitness (Y' 0).core) (H' : StageHistory source Y' B')
      (S : Segment H.endpoint H.endpoint H'.endpoint),
      S.retention = Retention.identity H.endpoint ∧ S.Plain ∧ S.changes =
        [.affine (Fin.append b u) (Fin.cons (u 0) b : Space (n + 1)) (rotateFirst n)] := by
  obtain ⟨ok, points⟩ := H.affine_step (calculus.1 H.endpoint).2.1
    (Fin.cons (u 0) b : Space (n + 1)) (rotateFirst n)
  let Mv := Move.affine (Fin.append b u) (Fin.cons (u 0) b : Space (n + 1)) (rotateFirst n)
  let H' := H.move Mv ok points
  have expands : H.endpoint.instructions ++
      (Change.affine (Fin.append b u) (Fin.cons (u 0) b : Space (n + 1)) (rotateFirst n) :
        Change M K).instructions = H'.endpoint.instructions := by
    rw [H.move_instructions Mv ok points]
    rfl
  exact ⟨_, _, H', Segment.single (H.move_earlier Mv ok points) rfl rfl _ expands, rfl,
    Segment.single_plain _ _ _ _ _, rfl⟩

end StageHistory

namespace LiftRequest

variable {X I Y J D : Endpoint source} {e r : ℕ} {C : Segment Y J D} {L : Layout C e r}
  (R : LiftRequest X I L)

/-- For a thickness request, the lifted segment opens with the reverse
Taylor block, the prescribed thickness change and the reorder of the
fresh input; every change is admissible.
Source: `05-elimination.tex:233–281,345–352,917–926`. -/
theorem lift_opening_thickness (calculus : Packages.FormulaPacketClosure source)
    {d n : ℕ} {b : Space n} {u : Space 1} {t : ThicknessFloor d n I.m I.k}
    (mode : R.mode = .thickness b u t) (depth : ℕ)
    (ratio : ℕ → Space 1) (hu : Tendsto ratio atTop (𝓝 u)) :
    ∃ (Tag' : Type) (G' : FlagSignature I.m I.k) (D' : ℕ)
      (Y' : Fin (D' + 1) → RealPacketField Tag' G' (n + 1) (Fin.cons (u 0) b : Space (n + 1)))
      (B' : PacketRegimeWitness (Y' 0).core) (H' : StageHistory source Y' B')
      (V : Segment X I H'.endpoint) (perm : List (Change I.m I.k)),
      V.retention = R.retention ∧ V.clock = R.clock ∧ R.mode.reorder perm ∧
      V.changes = reverseBlock J.n (I.d + 1) I.m I.k depth ++ R.mode.withStored (I.d + 1) :: perm ∧
      ∀ (j : ℕ) (c : Change I.m I.k), V.changes[j]? = some c → V.validChange j c := by
  obtain ⟨Tag', G', D', Y', B', H', V, hret, hclock, hch, valid⟩ :=
    R.lift_start_thickness calculus mode depth ratio hu
  obtain ⟨Y'', B'', H'', S, -, -, hS⟩ := H'.reorder_step calculus
  refine ⟨Tag', G', D', Y'', B'', H'', V.extend S,
    [.affine (Fin.append b u) (Fin.cons (u 0) b : Space (n + 1)) (rotateFirst n)],
    hret, hclock, ?_, ?_, ?_⟩
  · rw [mode]
    exact ⟨rotateFirst n, rotateFirst_castSucc n, rotateFirst_last n, rfl⟩
  · rw [Segment.extend_changes, hch, hS, List.append_assoc]
    rfl
  · refine Segment.extend_valid V S valid fun j c hc => ?_
    rw [hS] at hc
    rcases j with _ | j
    · cases Option.some.inj hc
      trivial
    · simp at hc

#print axioms rotateFirst_castSucc
#print axioms rotateFirst_last
#print axioms StageHistory.reorder_step
#print axioms LiftRequest.lift_opening_thickness

end LiftRequest

end Hilbert16.CleanRoom
