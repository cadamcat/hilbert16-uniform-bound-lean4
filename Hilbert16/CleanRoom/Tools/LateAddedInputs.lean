import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.ClosedAddedInputs
import Hilbert16.CleanRoom.Tools.ClosedFreeResiduals
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CoarseBlockClauses
import Hilbert16.CleanRoom.Tools.CorrectionsAfterFront
import Hilbert16.CleanRoom.Tools.RetestsStagesPrefix
import Hilbert16.CleanRoom.Tools.StageAddedInputs
/-! # The added inputs pass along a retest whose late corrections keep them

The added inputs pass from a stage of a retest which holds them to its end when
every operation keeps the first block of ordinary inputs and every correction
after that stage follows an operation outside every front run, whose
corrections keep the added inputs. This is the form read for a block whose
front run may correct its anchors.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:84–98,233–262,383–401`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- `Retention.passesAdded_of_keeps` for a block whose late corrections keep the
added inputs, when every correction after the stage is late. -/
theorem Retention.passesAdded_of_keeps_late {Z I V U W' : Endpoint source} {B : Segment Z I V}
    (late : B.retention.LateCorrectionsKeep) (hW' : W'.Earlier I) (hU : U.Earlier Z) (r : Retention U W')
    (keep : ∀ q ∈ W'.path, KeepsFirst (W'.n - U.n) q.instruction)
    (ins : B.retention.sameInsertion r) {p : ℕ} (hp : W'.n - U.n ≤ (W'.atStep p).n)
    (hpW : p ≤ W'.path.length)
    (lateAt : ∀ c, p ≤ c → W'.instructions[c]? = some .adjust → W'.LateAt c) :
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
    (fun c h₁ _ read a => by
      rw [fresh,size]
      exact late.at_earlier hW' read (lateAt c h₁ read) a)
  exact full.congr rfl (by rw [Nat.add_sub_cancel' hpW,W'.atStep_length]) _

/-- `Retention.ClosedPairs.passesAdded` for a block whose late corrections keep
the added inputs, when every correction after the stage is late. -/
theorem Retention.ClosedPairs.passesAdded_late {Z I V U W' : Endpoint source} {B : Segment Z I V}
    (late : B.retention.LateCorrectionsKeep) (hW' : W'.Earlier I) (hU : U.Earlier Z) {r : Retention U W'}
    {t : ℕ → ℕ} {front last strict : Bool} (pairs : Retention.ClosedPairs r t front last U.path W'.path strict)
    (ins : B.retention.sameInsertion r) {p : ℕ} (hp : W'.n - U.n ≤ (W'.atStep p).n)
    (hpW : p ≤ W'.path.length)
    (lateAt : ∀ c, p ≤ c → W'.instructions[c]? = some .adjust → W'.LateAt c) :
    (W'.atStep p).PassesAdded W' (W'.atStep_earlier p) (W'.n - U.n) r.freshFree :=
  Retention.passesAdded_of_keeps_late late hW' hU r pairs.keeps ins hp hpW lateAt

#print axioms Retention.passesAdded_of_keeps_late
#print axioms Retention.ClosedPairs.passesAdded_late

end Hilbert16.CleanRoom
