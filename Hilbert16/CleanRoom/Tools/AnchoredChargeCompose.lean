import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChargeScan
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.HitLogPullback
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Tools.DirectFactorInventory
import Hilbert16.CleanRoom.Tools.MatchedThicknessFloorCore
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
/-! # Charges of consecutive exact reference calculations

A continuation reads the preceding charges at the retained anchors.
Its own scalar stores and structural widths are charged on the same
selected width, with the same flag. Concatenation preserves these
actual charges. Source: `05-elimination.tex:264–281,419–423,636–659`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Factors

variable {m k : ℕ} (F : Hilbert16.Blueprint.FlagSignature m k)

/-- The scan of a list of changes uses the entire preceding list
at the next change, including the actual instructions of each store. -/
theorem inventory_append (ps : List Instruction) (xs ys : List (Change m k)) :
    inventory F ps (xs ++ ys) = inventory F ps xs ++ inventory F (ps ++ xs.flatMap Change.instructions) ys := by
  induction xs generalizing ps with
  | nil => simp [inventory]
  | cons x xs ih => simp only [List.cons_append,inventory,ih,List.flatMap_cons,List.append_assoc]

#print axioms inventory_append

end Hilbert16.CleanRoom.Factors

namespace Hilbert16.CleanRoom.Segment

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X J K E : Endpoint source}

set_option backward.isDefEq.respectTransparency false in
/-- The continuation carries the actual start references of the
previous calculation. Both complete charge inventories are then
read at the resulting selected clock. -/
theorem charges_extend_at_hits (C : Segment X J K) (S : Segment K K E)
    (ρ : ℕ → ℝ) (kept : K.AnchorsKept E S.earlier)
    (first : C.chargesAtHits ρ)
    (last : S.chargesAtHits (ρ ∘ J.indexAt K C.earlier)) : (C.extend S).chargesAtHits ρ := by
  have same : J.frame = K.frame := by rw [← J.first_frame,← K.first_frame,C.earlier.same_first]
  rcases J with ⟨Tag,M,K₀,N,d,G,c,Y,B,H⟩
  rcases K with ⟨Tag',M',K',N',d',G',c',Z,B',H'⟩
  change (⟨M,K₀,G⟩ : Σ (m : ℕ) (k : ℕ), FlagSignature m k) = ⟨M',K',G'⟩ at same
  have hm := congrArg (fun x : Σ (m : ℕ) (k : ℕ), FlagSignature m k => x.1) same
  have hk := congrArg (fun x : Σ (m : ℕ) (k : ℕ), FlagSignature m k => x.2.1) same
  have hf : HEq G G' := by cases same; rfl
  change M = M' at hm
  change K₀ = K' at hk
  subst M'
  subst K'
  obtain rfl := eq_of_heq hf
  let J := H.endpoint
  let K := H'.endpoint
  change Segment X J K at C
  change Segment K K E at S
  let Q := C.extend S
  let cs : List (Change M K₀) := C.changes
  let ss : List (Change M K₀) := S.changes
  have list : Q.changes = cs ++ ss := by
    rw [Segment.extend_changes]
    change cs ++ ss.map (Change.cast rfl rfl) = cs ++ ss
    rw [show (Change.cast (m := M) (k := K₀) rfl rfl) = id from funext fun _ => rfl,List.map_id]
  intro γ mem
  change Factors.moderate γ (fun a => J.field.scale (Q.atStart (E.anchors.point a))) (Q.hitScale ρ)
  change γ ∈ Factors.inventory G J.instructions Q.changes at mem
  rw [list,Factors.inventory_append,show J.instructions ++ cs.flatMap Change.instructions = K.instructions from C.expands] at mem
  have clock : Q.hitScale ρ = S.hitScale (ρ ∘ J.indexAt K C.earlier) := by
    unfold Segment.hitScale
    rw [show Q.earlier = C.earlier.trans S.earlier from rfl,Endpoint.indexAt_trans C.earlier S.earlier]
    rfl
  have read : ∀ᶠ a in atTop, Q.atStart (E.anchors.point a) = C.atStart (K.anchors.point (K.indexAt E S.earlier a)) := by
    filter_upwards [kept] with a ha
    rw [Segment.extend_atStart,Function.comp_apply]
    exact congrArg C.atStart ha
  rcases List.mem_append.mp mem with old | new
  · obtain ⟨N,moderate⟩ := first γ old
    refine ⟨N,?_⟩
    filter_upwards [(Endpoint.indexAt_strictMono S.earlier).tendsto_atTop.eventually moderate,read] with a ha hr
    rw [clock]
    have r : S.hitScale (ρ ∘ J.indexAt K C.earlier) a = C.hitScale ρ (K.indexAt E S.earlier a) := rfl
    rw [r,hr]
    exact ha
  · obtain ⟨N,moderate⟩ := last γ new
    refine ⟨N,?_⟩
    filter_upwards [moderate] with a ha
    have scale := C.earlier.read_monomial rfl γ (S.atStart (E.anchors.point a))
      (S.earlier.inside _ (E.anchors.admissible a))
    change monomialValue J.field γ (C.atStart (S.atStart (E.anchors.point a))) =
      monomialValue K.field γ (S.atStart (E.anchors.point a)) at scale
    change (Q.hitScale ρ a)^N ≤ monomialValue J.field γ (Q.atStart (E.anchors.point a)) ∧
      (Q.hitScale ρ a)^N ≤ (monomialValue J.field γ (Q.atStart (E.anchors.point a)))⁻¹
    rw [clock,Segment.extend_atStart,Function.comp_apply,scale]
    exact ha

#print axioms charges_extend_at_hits

end Hilbert16.CleanRoom.Segment
