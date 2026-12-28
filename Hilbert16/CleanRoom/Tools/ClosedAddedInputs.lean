import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.ClosedFreeResiduals
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RetestsStagesPrefix
import Hilbert16.CleanRoom.Tools.StageAddedInputs
import Hilbert16.CleanRoom.Tools.UniversalCoarse
import Hilbert16.CleanRoom.Transport
/-! # The added inputs along a closed retest

Every operation of a closed retest keeps the first block of ordinary inputs,
which the comparison adds: a paired operation replays an old one, and a quiet
operation is a selection or a cut. Once a stage holds that block, so does every
later stage, and every interchange fixes it. With corrections which keep the
added inputs, the added inputs pass from such a stage to the end of the retest,
also when quiet selections and cuts stand between its pairs.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–262,383–401`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- An affine interchange which leaves the first `e` ordinary inputs in place
fixes their base point and their linear part. -/
theorem keepsFirst_affine {N e : ℕ} {b' c' : Space N} {L' : Space N ≃L[ℝ] Space N}
    (keep : KeepsFirst e (.affine b' c' L')) (j' : Fin N) (small : j'.val < e) :
    b' j' = c' j' ∧ ∀ x, L' x j' = x j' := by
  have base := keep c' j' small
  rw [affineOrdinaryMap_base] at base
  refine ⟨base, fun x => ?_⟩
  have hx := keep x j' small
  have h0 := keep 0 j' small
  simp only [affineOrdinaryMap, map_zero, add_zero, Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hx h0
  linarith

/-- An operation which keeps the first `e` ordinary inputs keeps at least `e`
ordinary inputs. -/
theorem ActualStep.size_of_keepsFirst {U V : Endpoint source} {i : Instruction} (act : ActualStep U V i)
    {e : ℕ} (he : e ≤ U.n) (keep : KeepsFirst e i) : e ≤ V.n := by
  cases act with
  | absorb => exact he
  | move U M ok points => exact (move_first (k := 0) M he keep).1
  | solve => exact keep
  | adjust => exact he
  | narrow => exact he
  | select => exact he

/-- Along a path whose operations keep the first `e` ordinary inputs, every
stage after one with at least `e` ordinary inputs has at least `e`. -/
theorem Endpoint.size_from {E : Endpoint source} {e : ℕ}
    (keep : ∀ q ∈ E.path, KeepsFirst e q.instruction) {p : ℕ} (hp : e ≤ (E.atStep p).n) :
    ∀ d, p + d ≤ E.path.length → e ≤ (E.atStep (p+d)).n
  | 0, _ => hp
  | d+1, hd => by
    have prev := Endpoint.size_from keep hp d (by omega)
    have lt : p + d < E.path.length := by omega
    have bound : p + d < E.instructions.length := by simpa [Endpoint.instructions] using lt
    obtain ⟨i, read⟩ : ∃ i, E.instructions[p+d]? = some i := ⟨_, List.getElem?_eq_getElem bound⟩
    have act := E.each_actual (p+d) i read
    have mem : i ∈ E.instructions := by
      obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp read
      exact heq ▸ List.getElem_mem hlt
    simp only [Endpoint.instructions, List.mem_map] at mem
    obtain ⟨q, hq, eq⟩ := mem
    have kept : KeepsFirst e i := eq ▸ keep q hq
    exact act.size_of_keepsFirst prev kept

/-- The added inputs pass from a stage of a retest which holds them to its end,
when every operation of the retest keeps the first block of ordinary inputs and
its corrections keep the added inputs: the closed form of
`Retention.passesAdded_of_embedded`, with quiet selections and cuts allowed
between the pairs. -/
theorem Retention.passesAdded_of_keeps {Z I V U W' : Endpoint source} {B : Segment Z I V}
    (corrections : B.CorrectionsKeepAdded) (hW' : W'.Earlier I) (hU : U.Earlier Z) (r : Retention U W')
    (keep : ∀ q ∈ W'.path, KeepsFirst (W'.n - U.n) q.instruction)
    (ins : B.retention.sameInsertion r) {p : ℕ} (hp : W'.n - U.n ≤ (W'.atStep p).n)
    (hpW : p ≤ W'.path.length) :
    (W'.atStep p).PassesAdded W' (W'.atStep_earlier p) (W'.n - U.n) r.freshFree := by
  have fresh : r.freshFree = B.retention.freshFree := fresh_eq_of_heq hU.counts.2 hW'.counts.2 ins.2.1
  have size : W'.n - U.n = I.n - Z.n := ins.2.2.2
  have full := W'.passesAdded_steps (p := p) (e := W'.n - U.n) (fresh := r.freshFree)
    (W'.path.length - p) (by omega)
    (fun c h₁ h₂ => by
      have h := Endpoint.size_from keep hp (c - p) (by omega)
      rwa [Nat.add_sub_cancel' h₁] at h)
    (fun c i _ _ read => by
      intro N b' c' L' hi j' small
      have mem : i ∈ W'.instructions := by
        obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp read
        exact heq ▸ List.getElem_mem hlt
      simp only [Endpoint.instructions, List.mem_map] at mem
      obtain ⟨q, hq, eq⟩ := mem
      have kept := keep q hq
      rw [eq, hi] at kept
      exact keepsFirst_affine kept j' small)
    (fun c _ _ read a => by
      rw [fresh,size]
      exact corrections.at_earlier hW' read a)
  exact full.congr rfl (by rw [Nat.add_sub_cancel' hpW,W'.atStep_length]) _

/-- A closed pairing of the whole paths gives the pass of the added inputs from
every stage of the new chart which holds them. -/
theorem Retention.ClosedPairs.passesAdded {Z I V U W' : Endpoint source} {B : Segment Z I V}
    (corrections : B.CorrectionsKeepAdded) (hW' : W'.Earlier I) (hU : U.Earlier Z) {r : Retention U W'}
    {t : ℕ → ℕ} {front last strict : Bool} (pairs : Retention.ClosedPairs r t front last U.path W'.path strict)
    (ins : B.retention.sameInsertion r) {p : ℕ} (hp : W'.n - U.n ≤ (W'.atStep p).n)
    (hpW : p ≤ W'.path.length) :
    (W'.atStep p).PassesAdded W' (W'.atStep_earlier p) (W'.n - U.n) r.freshFree :=
  Retention.passesAdded_of_keeps corrections hW' hU r pairs.keeps ins hp hpW

#print axioms keepsFirst_affine
#print axioms ActualStep.size_of_keepsFirst
#print axioms Endpoint.size_from
#print axioms Retention.passesAdded_of_keeps
#print axioms Retention.ClosedPairs.passesAdded

end Hilbert16.CleanRoom
