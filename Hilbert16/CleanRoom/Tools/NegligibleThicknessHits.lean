import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Calibration
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.ThicknessAnchored
import Hilbert16.CleanRoom.ThicknessStep
import Hilbert16.CleanRoom.Tools.ExactTailSegment
import Hilbert16.CleanRoom.WidthScale
/-! # Exact hits of a negligible thickness

Choose the positive thickness power first. All-power negligibility
of the old last coordinate sends its divided value to zero, including
on a sequence on which that coordinate vanishes. The anchored
regular width equation yields exact old hits on a further tail.
Source: `05-elimination.tex:636–685,723–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T Tag : Type} {m n k M K l d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {G : FlagSignature M K} {c : Space l}
  {Y : Fin (d+1) → RealPacketField Tag G (l+1) (Fin.append c (0 : Space 1))}
  {B : PacketRegimeWitness (Y 0).core}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected thickness is an actual exact-hit change, preserves
all independent coordinates except the new transverse one, and
retains the available power room on this clock. -/
theorem negligible_thickness_hits (H : StageHistory source Y B)
    (calculus : Packages.FormulaPacketClosure source)
    (w : StageWidth H.endpoint) (regular : w.Regular H.endpoint)
    (power : ℕ) (hp : 0 < power)
    (small : ∀ᶠ a in atTop, |B.point a (Fin.castAdd K (Fin.last l))| ≤
      w.current H.endpoint (B.point a) ^ (power+1)) :
    ∃ (Tag' : Type) (d' : ℕ) (Z : Fin (d'+1) → RealPacketField Tag' G (l+1)
      (Fin.append c (0 : Space 1))) (D : PacketRegimeWitness (Z 0).core)
      (H' : StageHistory source Z D) (S : Segment H.endpoint H.endpoint H'.endpoint),
      S.Plain ∧ S.Hits ∧ S.changes = [.thickness c 0 ⟨w,power,hp⟩,.select] ∧
      (∀ j q, S.changes[j]? = some q → S.validChange j q) ∧
      (∀ x ∈ H'.endpoint.field.core.realDomain,
        S.input x (Fin.castAdd K (Fin.last l)) =
          w.current H.endpoint (S.input x) ^ power * x (Fin.castAdd K (Fin.last l))) ∧
      (∀ {k' : ℕ} (free : Fin k' → Fin K) (ρ : ℕ → ℝ) (pw : ℕ),
        (∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1) →
        RoomIn B.point ρ pw (frozenSlice free B.point) (Y 0).core.realDomain →
        RoomIn D.point (ρ ∘ S.index) pw (frozenSlice free D.point) (Z 0).core.realDomain) ∧
      (∃ jv : Fin (d'+1), ∀ x ∈ H'.endpoint.field.core.realDomain,
        (Z jv).value x = w.current H.endpoint (S.input x)) := by
  let width := w.current H.endpoint
  let law (x : Space ((l+1)+K)) : Space 1 := fun _ => x (Fin.castAdd K (Fin.last l)) / width x ^ power
  have conv : Tendsto (fun a => law (B.point a)) atTop (𝓝 (0 : Space 1)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    exact tendsto_thickness power regular.vanishes.1 regular.vanishes.2 small
  obtain ⟨Tag',d',Z,D,H',C,retain,plain,steps,valid,lower,free,eq,kept,room,stored,points,lim⟩ :=
    H.thickness_step_anchored calculus w regular power hp 0 law conv
  have hits := kept (regular.vanishes.1.mono fun a ha => by
    change B.point a (Fin.castAdd K (Fin.last l)) = width (B.point a) ^ power * law (B.point a) 0
    have pos : 0 < width (B.point a) := ha
    dsimp only [law]
    rw [mul_comm,div_mul_cancel₀ _ (pow_pos pos power).ne'])
  obtain ⟨s,hs,S,plainS,stepsS,inputS,indexS,hitsS,input,index⟩ := C.exact_tail plain hits
  let E := H'.subsequence s hs
  let R := C.extend S
  have wholeSteps : R.changes = [.thickness c 0 ⟨w,power,hp⟩,.select] := by
    rw [Segment.extend_changes,steps,stepsS]
    rfl
  have wholeValid : ∀ j q, R.changes[j]? = some q → R.validChange j q := by
    intro j q hq
    have read := hq
    rw [wholeSteps] at read
    rcases j with _ | j
    · have eqQ : q = .thickness c 0 ⟨w,power,hp⟩ := (Option.some.inj read).symm
      subst q
      simp only [Segment.validChange]
      rw [R.stage_zero_ThicknessStep]
      exact ⟨w,HEq.rfl,regular⟩
    · rcases j with _ | j
      · have : q = .select := (Option.some.inj read).symm
        subst q
        exact R.validChange_of_structural _ _ trivial
      · simp at read
  refine ⟨Tag',d',Z,reindex D s hs,E,R,plain,hitsS,wholeSteps,wholeValid,?_,?_,?_⟩
  · intro x inside
    rw [input,plain.input]
    exact eq x inside
  · intro k' f ρ pw unit initial
    have carry := room f ρ pw unit initial
    have read := carry.reindex hs.tendsto_atTop
    rw [plain.index] at index
    change RoomIn (D.point ∘ s) (ρ ∘ R.index) pw (frozenSlice f (D.point ∘ s)) (Z 0).core.realDomain
    rw [show R.index = H.endpoint.indexAt H'.endpoint C.earlier ∘ s from index]
    exact read
  · obtain ⟨jv,read⟩ := stored
    refine ⟨jv,fun x inside => ?_⟩
    rw [input,plain.input]
    exact read x inside

#print axioms negligible_thickness_hits

end Hilbert16.CleanRoom.StageHistory
