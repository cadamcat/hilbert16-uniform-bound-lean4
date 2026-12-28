import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
/-! # The factors of a chronological list at its actual input

A charge in the flattened list comes from one change, with all earlier
instructions visible there. The scale of any transported final point
can be read either before that change or at the initial chart.
Source: `05-elimination.tex:264–281,419–423,452–462,668–671`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E U : Endpoint source}

theorem Factors.mem_inventory_iff {γ : Space m} (F : FlagSignature m k)
    (ps : List Instruction) (cs : List (Change m k)) :
    γ ∈ inventory F ps cs ↔ ∃ j c, cs[j]? = some c ∧
      γ ∈ change F (ps ++ (cs.take j).flatMap Change.instructions) c := by
  induction cs generalizing ps with
  | nil => simp [inventory]
  | cons c cs ih =>
    rw [inventory, List.mem_append, ih]
    constructor
    · rintro (here | ⟨j, d, pos, later⟩)
      · exact ⟨0, c, rfl, by simpa using here⟩
      · exact ⟨j + 1, d, pos, by simpa only [List.take_succ_cons, List.flatMap_cons,
          List.append_assoc] using later⟩
    · rintro ⟨_ | j, d, pos, charge⟩
      · obtain rfl : c = d := Option.some.inj pos
        exact .inl (by simpa using charge)
      · exact .inr ⟨j, d, pos, by simpa only [List.take_succ_cons, List.flatMap_cons,
          List.append_assoc] using charge⟩

namespace Segment

variable (C : Segment X I E)

theorem scale_at_suffix (tail : U.Earlier E) (same : I.m = U.m) :
    (fun a l => U.field.scale (C.hitAt U tail a) (Fin.cast same l)) =
      (fun a => I.field.scale (C.atStart (E.anchors.point a))) := by
  obtain ⟨hu, readU⟩ := tail.current
  obtain ⟨hi, readI⟩ := C.earlier.current
  funext a l
  let j := Fin.cast C.sameFlag l
  have eqU := readU (E.anchors.point a) (E.anchors.admissible a) j
  have eqI := readI (E.anchors.point a) (E.anchors.admissible a) j
  simp only [j, Fin.cast_cast, Fin.cast_eq_self] at eqU eqI
  exact eqU.trans eqI.symm

def chargesAtHits (ρ : ℕ → ℝ) : Prop :=
  ∀ γ ∈ Factors.inventory I.F I.instructions C.changes,
    Factors.moderate γ (fun a => I.field.scale (C.atStart (E.anchors.point a))) (C.hitScale ρ)

theorem chargesAtHits_iff (ρ : ℕ → ℝ) :
    C.chargesAtHits ρ ↔
    ∀ j c, C.changes[j]? = some c →
      let U := C.stage j
      ∃ (tail : U.Earlier E) (same : I.m = U.m),
        ∀ γ ∈ Factors.change I.F (I.instructions ++ (C.changes.take j).flatMap Change.instructions) c,
          Factors.moderate γ
            (fun a l => U.field.scale (U.inputAt E tail (E.anchors.point a)) (Fin.cast same l))
            (ρ ∘ I.indexAt E C.earlier) := by
  constructor
  · intro h j c atj
    refine ⟨C.stage_earlier j, (C.atBoundary j).sameFlag, fun γ charge => ?_⟩
    have result := h γ ((Factors.mem_inventory_iff _ _ _).mpr ⟨j, c, atj, charge⟩)
    rw [← C.scale_at_suffix (C.stage_earlier j) (C.atBoundary j).sameFlag] at result
    exact result
  · intro h γ charge
    obtain ⟨j, c, atj, member⟩ := (Factors.mem_inventory_iff _ _ _).mp charge
    obtain ⟨tail, same, bound⟩ := h j c atj
    rw [← C.scale_at_suffix tail same]
    exact bound γ member

end Segment

#print axioms Factors.mem_inventory_iff
#print axioms Segment.scale_at_suffix
#print axioms Segment.chargesAtHits_iff

end Hilbert16.CleanRoom
