import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RegimeNear
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionScalarCounts
import Hilbert16.CleanRoom.Tools.RestrictionSolveReplay
import Hilbert16.CleanRoom.Tools.RestrictionStageInduction
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
/-! # Backward composition of the matched suffix input maps -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E D : Endpoint source}

/-- Any local property holding along the admitted regimes also holds
at the pulled-back late references, whenever their retained free
inputs are admitted. -/
theorem AlongFree.pulled_back {g : Retention E D} {test : Space (D.n+D.k) → Prop}
    (h : g.AlongFree test) {J : Endpoint source} (tail : D.Earlier J) :
    ∀ᶠ a in atTop, g.FreeAdmitted (D.inputAt J tail (J.anchors.point a)) →
      ∀ᶠ y in 𝓝 (D.inputAt J tail (J.anchors.point a)), test y := by
  let x := D.inputAt J tail ∘ J.anchors.point
  have inside (a : ℕ) : x a ∈ D.field.core.realDomain := tail.inside _ (J.anchors.admissible a)
  have tracks := tail.tracks_anchors
  obtain ⟨N,hn⟩ := eventually_atTop.mp (tracks.2.2 1 one_pos)
  apply eventually_of_subseq
  intro φ hφ
  let u := fun a => φ (a+N)
  have hu : StrictMono u := hφ.comp (fun _ _ lt => Nat.add_lt_add_right lt _)
  let A' := reindex D.anchors (D.indexAt J tail ∘ u) ((D.indexAt_strictMono tail).comp hu)
  obtain ⟨s,hs,W,eq⟩ := regimeAt_of_free_near A' D.field.core (x ∘ u)
    (fun a => inside _) (tracks.2.1.comp hu.tendsto_atTop)
    (fun a i => (hn _ ((Nat.le_add_left N a).trans (hφ.id_le _)) i).le)
  refine ⟨fun a => s a + N, ?_⟩
  have compare := h W
  rw [eq] at compare
  exact compare

/-- At every paired position the retained embedding is available,
including the final position after the last operation. -/
theorem StageReceipts.retention_at {p : Retention E D} {skip : ℕ}
    (h : p.StageReceipts skip) (len : D.path.length = E.path.length + skip)
    (pass : p.Passive) (a : ℕ) (ha : a ≤ E.path.length) :
    ∃ q : Retention (E.atStep a) (D.atStep (a+skip)), p.sameInsertion q := by
  rcases lt_or_eq_of_le ha with lt | rfl
  · obtain ⟨q,_,_,_,_,ins,_⟩ := h.adjacent lt
    exact ⟨q,ins⟩
  · rw [← len,E.atStep_length,D.atStep_length]
    exact ⟨p,HEq.rfl,HEq.rfl,pass,rfl⟩

/-- The suffix maps commute locally at the final selected anchors.
Going backward, the comparison already established on the later
suffix supplies admission of the old pulled-back free inputs for
the preceding one-step map comparison. -/
theorem StageReceipts.maps_at {p : Retention E D} {s : ℕ → ℕ}
    {skipCount : ℕ} (receipt : p.StageReceipts skipCount)
    (len : D.path.length = E.path.length + skipCount) (stage : p.SameStage s)
    (pass : p.Passive)
    (counts : ∀ a, (E.atStep a).d = (D.atStep (a+skipCount)).d)
    (base : ∀ q : Retention (E.atStep 0) (D.atStep (0+skipCount)),
      p.sameInsertion q → q.MatchesAlongFree) :
    ∀ a ≤ E.path.length, ∀ q : Retention (E.atStep a) (D.atStep (a+skipCount)),
      p.sameInsertion q → ∀ᶠ t in atTop, ∀ᶠ x in 𝓝 (D.anchors.point t),
        q.project ((D.atStep (a+skipCount)).inputAt D (D.atStep_earlier (a+skipCount)) x) =
          (E.atStep a).inputAt E (E.atStep_earlier a) (p.project x) := by
  have compare := receipt.compare_at adjacentComparison counts base
  have inductionResult : ∀ gap a : ℕ, a+gap = E.path.length →
      ∀ q : Retention (E.atStep a) (D.atStep (a+skipCount)), p.sameInsertion q →
        ∀ᶠ t in atTop, ∀ᶠ x in 𝓝 (D.anchors.point t),
          q.project ((D.atStep (a+skipCount)).inputAt D (D.atStep_earlier (a+skipCount)) x) =
            (E.atStep a).inputAt E (E.atStep_earlier a) (p.project x) := by
    intro gap
    induction gap with
    | zero =>
      intro a ha
      rw [Nat.add_zero] at ha
      subst a
      have final {U V : Endpoint source} (eu : U = E) (ev : V = D)
          (older : U.Earlier E) (newer : V.Earlier D)
          (q : Retention U V) (keep : p.sameInsertion q) :
          ∀ᶠ t in atTop, ∀ᶠ x in 𝓝 (D.anchors.point t),
            q.project (V.inputAt D newer x) = U.inputAt E older (p.project x) := by
        subst U
        subst V
        have count := counts E.path.length
        rw [← len,E.atStep_length,D.atStep_length] at count
        have eq := eq_of_sameInsertion pass keep count
        subst q
        simp only [Endpoint.inputAt_refl]
        exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => rfl
      intro q keep
      exact final E.atStep_length ((congrArg D.atStep len.symm).trans D.atStep_length)
        (E.atStep_earlier _) (D.atStep_earlier _) q keep
    | succ gap ih =>
      intro a ha q ins
      have lt : a < E.path.length := by omega
      obtain ⟨g,u,i,j,oldStage,keep,step,old,new⟩ := receipt.adjacent lt
      have same : g.sameInsertion q :=
        ⟨ins.1.trans keep.1.symm,ins.2.1.trans keep.2.1.symm,ins.2.2.1,
          ins.2.2.2.trans keep.2.2.2.symm⟩
      obtain rfl := eq_of_sameInsertion keep.2.2.1 same (counts a)
      obtain ⟨next,keepNext⟩ := receipt.retention_at len pass (a+1) (by omega)
      have nextIns : g.sameInsertion next :=
        ⟨keepNext.1.trans keep.1.symm,keepNext.2.1.trans keep.2.1.symm,
          keepNext.2.2.1,keepNext.2.2.2.trans keep.2.2.2.symm⟩
      have tailMaps := ih (a+1) (by omega) next keepNext
      have stepMaps := (adjacentComparisonAndMaps g next keep.2.2.1 nextIns
        (counts a) (counts (a+1)) old new step
        (compare a lt.le g keep)).2
      let oldStep := E.atStep_mono (Nat.le_succ a) (by omega : a+1 ≤ E.path.length)
      let newStep := D.atStep_mono (by omega : a+skipCount ≤ a+1+skipCount)
        (by omega : a+1+skipCount ≤ D.path.length)
      let oldTail := E.atStep_earlier (a+1)
      let newTail := D.atStep_earlier (a+1+skipCount)
      have admitted : ∀ᶠ t in atTop, next.FreeAdmitted
          ((D.atStep (a+1+skipCount)).inputAt D newTail (D.anchors.point t)) := by
        filter_upwards [tailMaps,stage.2.1] with t same hit
        have eq := same.self_of_nhds
        rw [hit] at eq
        have inside := oldTail.inside _ (E.anchors.admissible (s t))
        unfold FreeAdmitted
        rw [eq]
        exact (((E.atStep (a+1)).field.core.real_domain_product _).mp inside).2
      have here := (stepMaps oldStep newStep).pulled_back newTail
      have localStep := (here.and admitted).mono fun _ h => h.1 h.2
      exact local_maps_prepend g next p oldStep newStep oldTail newTail tailMaps localStep
  intro a ha
  exact inductionResult (E.path.length-a) a (by omega)

/-- State the suffix-map conclusion for any equal presentations of
the paired ancestors, independently of their position numbering. -/
theorem StageReceipts.maps_at_endpoints {p : Retention E D} {s : ℕ → ℕ}
    {skip : ℕ} (receipt : p.StageReceipts skip)
    (len : D.path.length = E.path.length + skip) (stage : p.SameStage s)
    (pass : p.Passive)
    (counts : ∀ a, (E.atStep a).d = (D.atStep (a+skip)).d)
    (base : ∀ q : Retention (E.atStep 0) (D.atStep (0+skip)), p.sameInsertion q → q.MatchesAlongFree)
    {a : ℕ} (ha : a ≤ E.path.length) {U V : Endpoint source}
    (old : U = E.atStep a) (new : V = D.atStep (a+skip))
    (oldTail : U.Earlier E) (newTail : V.Earlier D)
    (q : Retention U V) (ins : p.sameInsertion q) :
    ∀ᶠ t in atTop, ∀ᶠ x in 𝓝 (D.anchors.point t),
      q.project (V.inputAt D newTail x) = U.inputAt E oldTail (p.project x) := by
  subst U
  subst V
  exact receipt.maps_at len stage pass counts base a ha q ins

/-- The primitive receipt and matched step receipts reconstruct the
entire chronological comparison, with the original suffix maps at
the selected anchors. -/
theorem StageReceipts.chronological_of_primitive {p : Retention E D} {s : ℕ → ℕ}
    {skip : ℕ} (receipt : p.StageReceipts skip)
    (stage : p.SameStage s) (pass : p.Passive)
    (bound : skip ≤ 1) (selected : skip = 1 → D.instructions[0]? = some .select)
    {g : Retention E.first D.first} {u : ℕ → ℕ} (primitive : g.Primitive u)
    (insertion : p.sameInsertion g) : p.chronological s := by
  have len : D.path.length = E.path.length + skip := by
    have eq := receipt.length_eq
    rw [List.length_drop] at eq
    by_cases hs : skip ≤ D.path.length
    · omega
    · have : skip = 1 := by omega
      have first := selected this
      have lt := (List.getElem?_eq_some_iff.mp first).choose
      simp [Endpoint.instructions] at lt
      omega
  have base := initial_matchesAlongFree primitive insertion bound selected
  apply chronological.of_stageReceipts stage pass receipt bound selected
  intro old new oldMem newMem aligned q t qstage ins step
  obtain ⟨a,oldGet⟩ := List.mem_iff_getElem?.mp oldMem
  obtain ⟨b,newGet⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_drop newMem)
  have same : b = a+skip := by
    rw [D.ordered b new newGet,E.ordered a old oldGet] at aligned
    omega
  subst b
  have oldEq : old.before = E.atStep a := by simp [Endpoint.atStep,oldGet]
  have newEq : new.before = D.atStep (a+skip) := by simp [Endpoint.atStep,newGet]
  have ha := (List.getElem?_eq_some_iff.mp oldGet).choose
  rw [← Endpoint.inputAt_before oldMem,← Endpoint.inputAt_before (List.mem_of_mem_drop newMem)]
  exact receipt.maps_at_endpoints len stage pass (receipt.count_at bound selected) base ha.le oldEq newEq
    (Endpoint.before_earlier oldMem) (Endpoint.before_earlier (List.mem_of_mem_drop newMem)) q ins

#print axioms StageReceipts.chronological_of_primitive

#print axioms AlongFree.pulled_back
#print axioms StageReceipts.retention_at
#print axioms StageReceipts.maps_at

end Hilbert16.CleanRoom.Retention
