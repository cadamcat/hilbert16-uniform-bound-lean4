import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorFree
import Hilbert16.CleanRoom.Calculus.RetestAncestorClock
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.EachStep
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrozenInto
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveExpansion
import Hilbert16.CleanRoom.PassiveHistory
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.SectionInput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.MarkedDropReplay
import Hilbert16.CleanRoom.Tools.PhysicalReanchor
import Hilbert16.CleanRoom.Tools.PhysicalReferenceSelection
import Hilbert16.CleanRoom.Tools.PhysicalReplayModeration
import Hilbert16.CleanRoom.Tools.PhysicalSelectedGeometry
import Hilbert16.CleanRoom.Tools.PromotionPhysicalBack
import Hilbert16.CleanRoom.Tools.PromotionPhysicalLiterals
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RegularCenterCoordinate
import Hilbert16.CleanRoom.Tools.RegularPrefixReceipt
import Hilbert16.CleanRoom.Tools.RegularRetainedPlaces
import Hilbert16.CleanRoom.Tools.ReplayKinds
import Hilbert16.CleanRoom.Tools.RestrictionAxis
import Hilbert16.CleanRoom.Tools.SelectedCenterAnchors
import Hilbert16.CleanRoom.Tools.SelectedFieldsComposition
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.SelectedReferenceSection
import Hilbert16.CleanRoom.Tools.UnboundedAnchorRead
import Hilbert16.CleanRoom.Tools.UnboundedCenterLine
import Hilbert16.CleanRoom.Tools.UnboundedSection
import Hilbert16.CleanRoom.TrackedRegime
/-! # The projected center with a selection before its zero section

A replay of the projected center calculation on another chart takes its zero
section only after a selection of anchors: the section regime of the replaying
chart holds along a subsequence. The selection thins the zero hits and keeps
the fields, so the physical reference of the center and the re-anchoring at
the original hits stay at the regular ambient chart before the selection, and
the zero section of the re-anchored chart is a selected copy of the center.
Source: `05-elimination.tex:710–748,836–869,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X Z : Endpoint source}

/-- The projected center of a normalized axis whose zero section follows a
selection of the regular ambient chart. -/
def projectedSel (X : Endpoint source) (i : Fin (X.d+1)) (r : ℕ)
    (Z : Endpoint source) (j : Fin (Z.d+1)) (l : ℕ) (s : ℕ → ℕ) (w : ℕ → ℝ) : Prop :=
  StrictMono s ∧ (∀ a, Z.index a = X.index (s a)) ∧ Tendsto w atTop (𝓝 0) ∧
  ∃ (Y W W' J : Endpoint source) (z : Fin Y.n) (a : ℕ) (b : Space a) (u : Space 1)
    (start : Y.Earlier W) (mid : W.Earlier W') (step : W'.Earlier J) (pick : J.Earlier Z),
    axis X i r Y z ∧ J.n = a ∧ Y.n = a + 1 ∧ j.val = Y.d + 1 ∧
    W.instructions = Y.instructions ++
      [.absorb ((PacketFormula.base (Fin.last Y.d) :
        PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z r l (r-1))] ++
      Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last a))^[r-1]
        (PacketFormula.base (Fin.last Y.d).castSucc :
          PacketFormula (Y.d+2) (a+1) Y.m Y.k)) ∧
    (∃ sels : List Instruction, W'.instructions = W.instructions ++ sels ∧ ∀ x ∈ sels, x = .select) ∧
    J.instructions = W'.instructions ++ [.restrict a] ∧
    (∃ tail : List Instruction, Z.instructions = J.instructions ++ tail ∧ ∀ x ∈ tail, x = .select) ∧
    ∀ q, w q = derivativeValues Y z r (Y.indexAt Z ((start.trans (mid.trans step)).trans pick) q)

private theorem selects_follow (tail : List Instruction) (selects : ∀ i ∈ tail, i = .select)
    (j : InputPlace) : Follows Instruction.keeps tail j j := by
  induction tail with
  | nil => rfl
  | cons i tail ih =>
    have eq := selects i List.mem_cons_self
    subst i
    exact ⟨j,rfl,ih (fun i hi => selects i (List.mem_cons_of_mem _ hi))⟩

/-- A replayable change stays replayable when its counts are recast. -/
private theorem replayable_cast {m k m' k' : ℕ} (hm : m = m') (hk : k = k') {c : Change m k}
    (h : c.Replayable) : (Change.cast hm hk c).Replayable := by
  subst hm
  subst hk
  exact h

/-- The normalization segment of an axis: a plain segment with exact hits
whose changes are the store of the division and the affine normalization. -/
theorem axis_segment_kinds {i : Fin (X.d+1)} {r : ℕ} {Y : Endpoint source} {z : Fin Y.n} (h : axis X i r Y z) :
    ∃ B : Segment X X Y, B.Plain ∧ B.Hits ∧ 0 < B.shape.length ∧ (∀ c ∈ B.changes, c.Structural) ∧
      (∀ c ∈ B.changes, c.Replayable) := by
  obtain ⟨prior, _, _, _, nz, c, L, steps⟩ := h
  let j := X.instructions.length
  have pos₀ : Y.atStep j = X := by
    simpa only [j, Endpoint.instructions, List.length_map] using Endpoint.Earlier.atStep_length prior
  have pos₂ : Y.atStep (j + 2) = Y := by
    have len : Y.path.length = j + 2 := by
      have len := congrArg List.length steps
      simp only [List.length_append, List.length_cons, List.length_nil, Endpoint.instructions,
        List.length_map] at len
      simpa only [j, Endpoint.instructions, List.length_map] using len
    rw [← len, Endpoint.atStep_length]
  have first : Y.instructions[j]? = some (.absorb (X.division i nz)) := by
    rw [steps, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  have second : Y.instructions[j+1]? = some (.affine X.b c L) := by
    rw [steps, List.getElem?_append_right (by omega : X.instructions.length ≤ j + 1)]
    rw [show j + 1 - X.instructions.length = 1 by simp [j]]
    rfl
  have h₁ := Y.each_exact_affine j _ first
  have h₂ := Y.each_exact_affine (j + 1) _ second
  have g₁ := Endpoint.EachStep.earlier Y j _ first
  have g₂ := Endpoint.EachStep.earlier Y (j + 1) _ second
  rw [pos₀] at g₁ h₁
  rw [show j + 1 + 1 = j + 2 by omega, pos₂] at g₂ h₂
  let B : Segment X X Y :=
    { retention := Retention.identity X
      clock := id
      initial := Or.inl ⟨rfl, HEq.rfl, rfl⟩
      earlier := prior
      sameFlag := (Endpoint.Earlier.current prior).choose.symm
      sameFree := (Endpoint.Earlier.oldFree prior).choose
      changes := [.store (X.division i nz), .affine X.b c L]
      expands := steps.symm }
  have plain : B.Plain := ⟨rfl, rfl⟩
  refine ⟨B, plain, plain.hits ?_, (by change 0 < 1; decide), ?_, ?_⟩
  · intro a
    rw [plain.input, plain.index]
    change X.inputAt Y (g₁.trans g₂) (Y.anchors.point a) = X.anchors.point (X.indexAt Y (g₁.trans g₂) a)
    rw [Endpoint.inputAt_trans g₁ g₂, Endpoint.indexAt_trans g₁ g₂, Function.comp_apply,
      Function.comp_apply, h₂ g₂ a, h₁ g₁ _]
  · intro change mem
    change change ∈ [Change.store (X.division i nz), Change.affine X.b c L] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> trivial
  · intro change mem
    change change ∈ [Change.store (X.division i nz), Change.affine X.b c L] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> trivial

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected projection has its physical reference in the regular ambient
chart which precedes the selection and the zero section. -/
theorem projectedSel.physical_reference_receipts_with_regular {i : Fin (X.d+1)} {p : ℕ}
    {j : Fin (Z.d+1)} {l : ℕ} {s : ℕ → ℕ} {w : ℕ → ℝ}
    (h : projectedSel X i p Z j l s w) (hp : 0 < p) :
    ∃ (Y W W' J : Endpoint source) (z : Fin Y.n) (a : ℕ) (dim : W.n = a+1)
      (start : Y.Earlier W) (mid : W.Earlier W') (step : W'.Earlier J) (pick : J.Earlier Z),
      ∃ (axisH : axis X i p Y z) (B : Segment Y Y W), SectionOf W' J ∧
        (∃ sels : List Instruction, W'.instructions = W.instructions ++ sels ∧ ∀ x ∈ sels, x = .select) ∧
        J.instructions = W'.instructions ++ [.restrict a] ∧ j.val = Y.d + 1 ∧
        B.Plain ∧ (∀ c ∈ B.changes, c.Structural) ∧ (∀ c ∈ B.changes, c.Replayable) ∧
        (∀ q, X.indexAt Y axisH.1 (Y.indexAt W start (W.indexAt Z (mid.trans (step.trans pick)) q)) = s q) ∧
        (∃ tail : List Instruction, Z.instructions = J.instructions ++ tail ∧
          ∀ c ∈ tail, c = .select) ∧
      ∃ x : ℕ → Space (W.n+W.k),
        Tracks W.anchors.point W.b x (W.indexAt Z (mid.trans (step.trans pick))) ∧
        (∀ q, x q (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last a))) = w q) ∧
        (∀ q j, j ≠ Fin.castAdd W.k (Fin.cast dim.symm (Fin.last a)) →
          x q j = W.inputAt Z (mid.trans (step.trans pick)) (Z.anchors.point q) j) ∧
        (∀ᶠ q in atTop, x q ∈ W.field.core.realDomain ∧
          Y.inputAt W start (x q) =
            Y.anchors.point (Y.indexAt Z (start.trans (mid.trans (step.trans pick))) q) ∧
          X.inputAt Y axisH.1 (Y.inputAt W start (x q)) = X.anchors.point (s q)) ∧
        ∃ (b : Space a) (u : Space 1), Y.n = a+1 ∧
          W.instructions = Y.instructions ++
            [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z p l (p-1))] ++
            Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last a))^[p-1]
              (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k)) := by
  obtain ⟨_,clock,small,Y,W,W',J,z,a,b,u,start,mid,step,pick,axisH,dimJ,dimY,slot,steps,⟨sels,midSteps,allSels⟩,
    sectionSteps,tail,read⟩ := h
  obtain ⟨BW',HW',rfl,_,_,_⟩ := mid.select_only_receipt sels midSteps allSels
  let later : W.Earlier Z := mid.trans (step.trans pick)
  let prior : Y.Earlier Z := start.trans later
  let f : PacketFormula (Y.d+1) Y.n Y.m Y.k :=
    (PacketFormula.base (Fin.last Y.d)).centerSum z p l (p-1)
  let g : PacketFormula (Y.d+2) (a+1) Y.m Y.k :=
    (PacketFormula.deriv (Fin.last a))^[p-1] (.base (Fin.last Y.d).castSucc)
  obtain ⟨rest,eq,selects⟩ := tail
  -- the retained inputs of the center line
  have suff : Z.instructions.drop Y.instructions.length =
      [.absorb f] ++ Replacement.regular b u 0 g ++ sels ++ [.restrict a] ++ rest := by
    rw [eq,sectionSteps,midSteps,steps]
    simp [f,g,List.append_assoc]
  have retainedMaps := Z.retained_suffixes Y prior
  have retainedAnchors := Z.retained_anchor_suffixes Y prior
  rw [suff] at retainedMaps retainedAnchors
  have noAdjust : ∀ i ∈ [.absorb f] ++ Replacement.regular b u 0 g ++ sels ++ [.restrict a] ++ rest,
      i ≠ .adjust := by
    intro instr hi bad
    subst instr
    rcases List.mem_append.mp hi with hi | hi
    · rcases List.mem_append.mp hi with hi | hi
      · rcases List.mem_append.mp hi with hi | hi
        · simp [Replacement.regular,Replacement.withFresh] at hi
        · exact Instruction.noConfusion (allSels .adjust hi)
      · simp at hi
    · exact Instruction.noConfusion (selects .adjust hi)
  obtain ⟨_,_,maps⟩ := retainedMaps
  obtain ⟨_,anchors⟩ := retainedAnchors noAdjust
  have retained : ∀ q (v : Fin (Y.n+Y.k)), v ≠ Fin.castAdd Y.k z →
      Y.inputAt Z prior (Z.anchors.point q) v = Y.anchors.point (Y.indexAt Z prior q) v := by
    intro q v ne
    let place := InputPlace.ofIndex v
    have ret : place.retained a := by
      unfold place
      induction v using Fin.addCases with
      | left v =>
        rw [InputPlace.ofIndex_left]
        change v.val < a
        have different : v ≠ z := fun e => ne (congrArg (Fin.castAdd Y.k) e)
        have zlast := axisH.2.2.2.1
        have vl := v.isLt
        by_contra! h
        exact different (Fin.ext (by omega))
      | right v => simp [InputPlace.ofIndex_right,InputPlace.retained]
    have follow : Follows Instruction.keeps
        ([.absorb f] ++ Replacement.regular b u 0 g ++ sels ++ [.restrict a] ++ rest) place place := by
      rw [follows_append]
      refine ⟨place,?_,selects_follow rest selects place⟩
      rw [follows_append]
      refine ⟨place,?_,(follows_single _ _ _ _).mpr ⟨ret,rfl⟩⟩
      rw [follows_append]
      refine ⟨place,?_,selects_follow sels allSels place⟩
      rw [follows_append]
      exact ⟨place,(follows_single _ _ _ _).mpr rfl,Replacement.withFresh_keeps b u 0 g _ ret⟩
    have valid := InputPlace.valid_index v
    have lhs := (maps place place follow valid).2 (Z.anchors.point q)
    have rhs := (anchors place place follow valid).2 q
    exact ((InputPlace.read_index _ v).symm.trans lhs).trans
      (rhs.symm.trans (InputPlace.read_index _ v))
  -- the zero section after the selection
  obtain ⟨dim,_,_,_,zero⟩ := HW'.endpoint.restrict_inputAt step sectionSteps
  change W.n = a+1 at dim
  have idMid : W.inputAt HW'.endpoint mid = id :=
    eq_of_heq (mid.select_only_input sels midSteps allSels)
  have zeroW (q : ℕ) : W.inputAt Z later (Z.anchors.point q)
      (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last a))) = 0 := by
    rw [Endpoint.inputAt_trans mid (step.trans pick),idMid,Function.id_comp,
      Endpoint.inputAt_trans step pick,Function.comp_apply]
    exact zero _ _ (by simp)
  have oldValue (q : ℕ) : w q = derivativeValues Y z p (Y.indexAt Z (start.trans later) q) := read q
  obtain ⟨x,track,physical,unchanged,exactHits⟩ := physical_regular_reference b u axisH.2.2.1 hp
    dimY axisH.2.2.2.1 dim start later steps w small oldValue zeroW retained
  let B : Segment Y Y W :=
    { retention := Retention.identity Y
      clock := id
      initial := Or.inl ⟨rfl,HEq.rfl,rfl⟩
      earlier := start
      sameFlag := (Endpoint.Earlier.current start).choose.symm
      sameFree := (Endpoint.Earlier.oldFree start).choose
      changes := [.store ((PacketFormula.base (Fin.last Y.d) :
          PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z p l (p-1)),
        .regular b u 0 ((PacketFormula.deriv (Fin.last a))^[p-1]
          (PacketFormula.base (Fin.last Y.d).castSucc :
            PacketFormula (Y.d+2) (a+1) Y.m Y.k))]
      expands := by rw [steps]; simp [Change.instructions,List.append_assoc] }
  have tick (q : ℕ) : X.indexAt Y axisH.1 (Y.indexAt Z prior q) = s q := by
    apply X.history.strict.injective
    have e₁ := congrFun (Endpoint.ancestor_clock axisH.1).2 (Y.indexAt Z prior q)
    have e₂ := congrFun (Endpoint.ancestor_clock prior).2 q
    exact e₁.trans (e₂.trans (clock q))
  refine ⟨Y,W,HW'.endpoint,J,z,a,dim,start,mid,step,pick,axisH,B,SectionOf.of_restrict step sectionSteps,
    ⟨sels,midSteps,allSels⟩,sectionSteps,slot,⟨rfl,rfl⟩,?_,?_,?_,⟨rest,eq,selects⟩,x,track,physical,unchanged,?_,
    ⟨b,u,dimY,steps⟩⟩
  · intro c hc
    change c ∈ [.store _, .regular b u 0 _] at hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl <;> trivial
  · intro c hc
    change c ∈ [.store _, .regular b u 0 _] at hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl <;> trivial
  · intro q
    have e := congrFun (Endpoint.indexAt_trans start later) q
    exact (congrArg (X.indexAt Y axisH.1) e).symm.trans (tick q)
  obtain ⟨B₀,plain,hits,_,_,_⟩ := axis_segment axisH
  filter_upwards [exactHits] with q hq
  refine ⟨hq.1,hq.2,?_⟩
  have original := hits.exact_hit (Y.indexAt Z prior q)
  rw [plain.input,plain.index] at original
  change X.inputAt Y axisH.1 (Y.anchors.point (Y.indexAt Z prior q)) =
    X.anchors.point (X.indexAt Y axisH.1 (Y.indexAt Z prior q)) at original
  rw [hq.2,original,tick q]

#print axioms axis_segment_kinds
#print axioms projectedSel.physical_reference_receipts_with_regular

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected projected center can be realized as the actual zero
section of a regular chart which hits the original physical points.
Its lower fields are identical and its lower anchors are the selected
anchors of the original projected center. The ambient history before
restriction is a structural segment with exact original hits. -/
theorem projectedSel.physical_selected_section_with_geometry {i : Fin (X.d+1)} {p : ℕ}
    {j : Fin (Z.d+1)} {l : ℕ} {s : ℕ → ℕ} {w : ℕ → ℝ}
    (h : projectedSel X i p Z j l s w) (hp : 0 < p) (N : ℕ) :
    Reached source fun U => Reached source fun K =>
      ∃ (C : Segment X X U) (t : ℕ → ℕ) (a : ℕ) (dim : U.n = a+1),
        ∃ sec : SectionOf U K, C.Plain ∧ C.Hits ∧ (∀ c ∈ C.changes, c.Structural) ∧
        (∀ c ∈ C.changes, c.Replayable) ∧ 0 < C.shape.length ∧ Nonempty (RegularPrefixReceipt C i p) ∧
        (∃ xs : List Instruction, (∀ q ∈ xs, q ≠ .adjust) ∧
          U.instructions = X.instructions ++ xs ++ [.select,.select,.adjust]) ∧
        (∀ nz : ¬ (X.slots i).core.tree.array.IsZero,
          C.literalFactors = [-exponentCoordinates X.m (X.firstExponent i nz)]) ∧
        (∃ back : Space (X.n+X.k) → Space U.n,
          (∀ x ∈ U.field.core.realDomain, back (C.input x) = U.field.ordinaryInput x) ∧
          ∃ A : ℝ, 0 < A ∧ ∀ᶠ q in atTop,
            DifferentiableAt ℝ back (X.anchors.point (C.index q)) ∧
              ‖fderiv ℝ back (X.anchors.point (C.index q))‖ ≤ A) ∧
        StrictMono t ∧ (∀ q, N ≤ t q) ∧ C.index = s ∘ t ∧ Z.SelectedFields K t ∧
        (∀ M, Factors.named M K.instructions = Factors.named M Z.instructions) ∧
        (∀ q, U.anchors.point q (Fin.castAdd U.k (Fin.cast dim.symm (Fin.last a))) = w (t q)) ∧
        ∃ (Y : Endpoint source) (z : Fin Y.n) (prior : Y.Earlier U) (oldPrior : Y.Earlier Z),
          axis X i p Y z ∧ j.val = Y.d + 1 ∧
          (∃ (W : Endpoint source) (b : Space a) (u : Space 1) (_ : Y.Earlier W) (_ : W.Earlier U),
            Y.n = a+1 ∧
            W.instructions = Y.instructions ++
              [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z p l (p-1))] ++
              Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last a))^[p-1]
                (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k)) ∧
            U.instructions = W.instructions ++ [.select,.select,.adjust]) ∧
          (∀ q, Y.inputAt U prior (U.anchors.point q) =
            Y.anchors.point (Y.indexAt Z oldPrior (t q))) ∧
          (∀ x ∈ U.field.core.realDomain,
            ambientJet (List.replicate (p-1) (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value
              (Y.inputAt U prior x) = x sec.transverseIndex) ∧
          (∀ i : Fin (Y.n+Y.k), i ≠ Fin.castAdd Y.k z →
            ∃ j : Fin (U.n+U.k), j ≠ sec.transverseIndex ∧
              InputPlace.ofIndex j = InputPlace.ofIndex i ∧ ∀ x, Y.inputAt U prior x i = x j) ∧
          ∃ j' : Fin (K.d+1), HEq j' j ∧ ∀ x ∈ K.field.core.realDomain,
            (K.slots j').value x =
              Y.history.value ((PacketFormula.base (Fin.last Y.d) : Y.Expression).centerSum z p l (p-1))
                (Y.inputAt U prior (U.inputAt K sec.2.2.2.1 x)) := by
  obtain ⟨Y,W,W',J,z,a,dim,start,mid,step,pick,axisH,B,sect,⟨sels,midSteps,allSels⟩,sectionInstr,slotY,Bp,Bst,Brep,tick,tail,x,track,
    physical,unchanged,exactHits,b₀,u₀,dimY,regularSteps⟩ := h.physical_reference_receipts_with_regular hp
  obtain ⟨BW',HW',rfl,oldW',_,_⟩ := mid.select_only_receipt sels midSteps allSels
  let later : W.Earlier Z := mid.trans (step.trans pick)
  have idMid : W.inputAt HW'.endpoint mid = id :=
    eq_of_heq (mid.select_only_input sels midSteps allSels)
  obtain ⟨tail,steps,all⟩ := tail
  have fixed : ∀ᶠ q in atTop, ∀ j, x q (Fin.natAdd W.n (W.oldFree j)) =
      W.anchors.point (W.indexAt Z later q) (Fin.natAdd W.n (W.oldFree j)) := by
    refine Eventually.of_forall fun q j => ?_
    have ne : Fin.natAdd W.n (W.oldFree j) ≠ Fin.castAdd W.k (Fin.cast dim.symm (Fin.last a)) := by
      intro eq
      have val := congrArg Fin.val eq
      change W.n + (W.oldFree j).val = a at val
      omega
    exact (unchanged q _ ne).trans (Endpoint.Earlier.transported_fixed later q j)
  obtain ⟨t,B',H',S,ht,Sp,Ssteps,points,inp,idx,good⟩ :=
    Endpoint.Earlier.physical_reanchor later track (exactHits.mono fun _ eq => eq.1) fixed
      (exactHits.and (eventually_ge_atTop N))
  let U := H'.endpoint
  let tJ := J.indexAt Z pick ∘ t
  have htJ : StrictMono tJ := (Endpoint.indexAt_strictMono pick).comp ht
  have offAxis (q : ℕ) (j : Fin (W.n+W.k)) (ne : j.val ≠ a) :
      B'.point q j = HW'.endpoint.inputAt J step (J.anchors.point (tJ q)) j := by
    have ne' : j ≠ Fin.castAdd W.k (Fin.cast dim.symm (Fin.last a)) := by
      intro eq
      apply ne
      simpa only [Fin.val_castAdd,Fin.val_cast,Fin.val_last] using congrArg Fin.val eq
    rw [points,Function.comp_apply,unchanged (t q) j ne',Endpoint.inputAt_trans mid (step.trans pick),idMid,
      Function.id_comp,Endpoint.inputAt_trans step pick,Function.comp_apply,pick.select_only_anchors tail steps all]
    rfl
  have free : H'.oldFree = W.oldFree := by
    obtain ⟨eq,read⟩ := S.earlier.oldFree
    ext j
    have h := read j
    change Fin.cast eq (W.oldFree j) = H'.oldFree j at h
    simpa using congrArg Fin.val h.symm
  have time : U.index = J.index ∘ tJ := by
    rw [S.earlier.index_eq,idx]
    funext q
    exact (congrFun later.index_eq (t q)).symm.trans (congrFun pick.index_eq (t q))
  obtain ⟨K,section',selected⟩ :=
    step.selected_section_at_reference sectionInstr step B' H' tJ htJ (free.trans oldW'.symm) time offAxis
  have lower := (pick.select_only_receipt tail steps all).cancel selected
  obtain ⟨C₀,C₀p,C₀h,C₀shape,C₀st,C₀rep⟩ := axis_segment_kinds axisH
  let C₁ := C₀.extend B
  let C := C₁.extend S
  have Cp : C.Plain := C₀p
  have C₁idx : C₁.index = X.indexAt Y axisH.1 ∘ Y.indexAt W start := by
    rw [Segment.extend_index,C₀p.index]
  have Cidx : C.index = s ∘ t := by
    rw [Segment.extend_index,C₁idx,idx]
    funext q
    exact tick (t q)
  have Ch : C.Hits := Cp.hits (fun q => by
    rw [Segment.extend_input,Segment.extend_input,C₀p.input,Cidx]
    change X.inputAt Y axisH.1 (Y.inputAt W start (W.inputAt U S.earlier (B'.point q))) = X.anchors.point (s (t q))
    rw [inp,id_eq,points,Function.comp_apply]
    exact (good q).1.2.2)
  have Cst : ∀ c ∈ C.changes, c.Structural := by
    intro c hc
    change c ∈ C₁.changes ++ S.changes.map (Change.cast C₁.sameFlag.symm C₁.sameFree.symm) at hc
    rcases List.mem_append.mp hc with left | right
    · change c ∈ C₀.changes ++ B.changes.map (Change.cast C₀.sameFlag.symm C₀.sameFree.symm) at left
      rcases List.mem_append.mp left with left | right
      · exact C₀st c left
      · obtain ⟨c',hc',rfl⟩ := List.mem_map.mp right
        exact Change.Structural.cast _ _ (Bst c' hc')
    · obtain ⟨c',hc',rfl⟩ := List.mem_map.mp right
      rw [Ssteps] at hc'
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc'
      rcases hc' with rfl | rfl | rfl <;> exact Change.Structural.cast _ _ trivial
  have Crep : ∀ c ∈ C.changes, c.Replayable := by
    intro c hc
    change c ∈ C₁.changes ++ S.changes.map (Change.cast C₁.sameFlag.symm C₁.sameFree.symm) at hc
    rcases List.mem_append.mp hc with left | right
    · change c ∈ C₀.changes ++ B.changes.map (Change.cast C₀.sameFlag.symm C₀.sameFree.symm) at left
      rcases List.mem_append.mp left with left | right
      · exact C₀rep c left
      · obtain ⟨c',hc',rfl⟩ := List.mem_map.mp right
        exact replayable_cast _ _ (Brep c' hc')
    · obtain ⟨c',hc',rfl⟩ := List.mem_map.mp right
      rw [Ssteps] at hc'
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc'
      rcases hc' with rfl | rfl | rfl <;> exact replayable_cast _ _ trivial
  have Cshape : 0 < C.shape.length := by
    change 0 < (C.changes.filterMap Change.shape).length
    change 0 < ((C₁.changes ++ S.changes.map (Change.cast C₁.sameFlag.symm C₁.sameFree.symm)).filterMap
      Change.shape).length
    change 0 < (((C₀.changes ++ B.changes.map (Change.cast C₀.sameFlag.symm C₀.sameFree.symm)) ++
      S.changes.map (Change.cast C₁.sameFlag.symm C₁.sameFree.symm)).filterMap Change.shape).length
    have first : 0 < (C₀.changes.filterMap Change.shape).length := C₀shape
    rw [List.filterMap_append,List.filterMap_append,List.length_append,List.length_append]
    omega
  have prefixReceipt : Nonempty (RegularPrefixReceipt C i p) := by
    have dimV : U.n=a+1 := dim
    have lastIndex : section'.transverseIndex =
        Fin.castAdd U.k (Fin.cast dimV.symm (Fin.last a)) := by
      unfold SectionOf.transverseIndex
      apply congrArg (Fin.castAdd U.k)
      apply Fin.ext
      have eq := section'.1
      change U.n = K.n+1 at eq
      simp only [Fin.val_cast,Fin.val_last]
      omega
    have Wsteps : U.instructions = W.instructions ++ [.select,.select,.adjust] := by
      rw [← S.expands,Ssteps]
      rfl
    apply regular_prefix_receipt C Cp Ch Cst axisH start S.earlier section' b₀ u₀ dimY dimV regularSteps
      [.select,.select,.adjust] Wsteps
    · intro ins mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl
      all_goals first | exact Or.inl rfl | exact Or.inr rfl
    · intro y hy
      have read := center_coordinate b₀ u₀ dimY axisH.2.2.2.1 start S.earlier regularSteps y hy
      rw [inp,id_eq] at read
      have hwDim : W.n=a+1 := dim
      rw [InputPlace.read,dite_eq_left (by omega : a < W.n)] at read
      rw [lastIndex]
      exact read
  apply H'.endpoint.reached
  apply K.reached
  refine ⟨C,t,a,dim,section',Cp,Ch,Cst,Crep,Cshape,prefixReceipt,?_,?_,?_,ht,fun q => (good q).2,Cidx,lower,
    ?_,?_,?_⟩
  · have hXW : X.Earlier W := axisH.1.trans start
    obtain ⟨_,_,_,_,nz,c,L,axisSteps⟩ := axisH
    have moved : U.instructions = W.instructions ++ [.select,.select,.adjust] := by
      rw [← S.expands,Ssteps]
      rfl
    have lenX : X.instructions.length = X.path.length := by simp [Endpoint.instructions]
    refine ⟨W.instructions.drop X.path.length,?_,?_⟩
    · intro q hq
      rw [← lenX,regularSteps,axisSteps] at hq
      simp only [List.append_assoc,List.drop_left,List.mem_append,List.mem_cons,List.not_mem_nil,
        or_false,or_assoc] at hq
      rcases hq with rfl | rfl | rfl | hq
      · intro h
        cases h
      · intro h
        cases h
      · intro h
        cases h
      · exact Change.instructions_ne_adjust (.regular _ _ _ _) trivial q hq
    · rw [moved]
      conv_lhs => rw [← List.take_append_drop X.path.length W.instructions,hXW.instructions_eq]
  · intro nz
    have moved : U.instructions = W.instructions ++ [.select,.select,.adjust] := by
      rw [← S.expands,Ssteps]
      rfl
    obtain ⟨_,lits⟩ := physical_prefix_literals C axisH b₀ u₀ regularSteps moved
    exact lits
  · obtain ⟨back,backRead,A,hA,backBound⟩ := physical_back_reading axisH b₀ u₀ dimY dim start H' S.earlier inp
      regularSteps
    refine ⟨back,?_,A,hA,?_⟩
    · intro x hx
      rw [Cp.input]
      exact backRead x hx
    · filter_upwards [backBound] with q hq
      have hit : X.anchors.point (C.index q) = X.inputAt H'.endpoint ((axisH.1.trans start).trans S.earlier)
          (B'.point q) := by
        rw [← Ch.exact_hit q,Cp.input]
        rfl
      rw [hit]
      exact hq
  · intro M
    have moved : U.instructions = W.instructions ++ [.select,.select,.adjust] := by
      rw [← S.expands,Ssteps]
      rfl
    rw [section'.2.2.2.2,moved,steps,sectionInstr,midSteps,Factors.named_select_tail _ _ all,
      Factors.named_section,Factors.named_section,Factors.named_select_tail _ _ allSels]
    simp [Factors.named_append,Factors.remember]
  · intro q
    change B'.point q (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last a))) = w (t q)
    rw [points,Function.comp_apply,physical]
  · let prior := start.trans S.earlier
    let oldPrior := start.trans later
    have dimV : U.n=a+1 := dim
    have lastIndex : section'.transverseIndex =
        Fin.castAdd U.k (Fin.cast dimV.symm (Fin.last a)) := by
      unfold SectionOf.transverseIndex
      apply congrArg (Fin.castAdd U.k)
      apply Fin.ext
      have eq := section'.1
      change U.n = K.n+1 at eq
      simp only [Fin.val_cast,Fin.val_last]
      omega
    have Wsteps : U.instructions = W.instructions ++ [.select,.select,.adjust] := by
      rw [← S.expands,Ssteps]
      rfl
    refine ⟨Y,z,prior,oldPrior,axisH,slotY,⟨W,b₀,u₀,start,S.earlier,dimY,regularSteps,Wsteps⟩,?_,?_,?_,?_⟩
    · intro q
      change Y.inputAt U prior (B'.point q) = _
      rw [Endpoint.inputAt_trans start S.earlier,inp,Function.comp_id,points]
      exact (good q).1.2.1
    · intro y hy
      have read := center_coordinate b₀ u₀ dimY axisH.2.2.2.1 start S.earlier regularSteps y hy
      rw [inp,id_eq] at read
      have hwDim : W.n = a+1 := dim
      rw [InputPlace.read,dite_eq_left (by omega : a < W.n)] at read
      rw [lastIndex]
      exact read
    · rw [lastIndex]
      apply Endpoint.regular_retained_other_places b₀ u₀ axisH.2.2.2.1 dimY dimV start S.earlier regularSteps
      intro c hc place
      rw [Wsteps,List.drop_left] at hc
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl | rfl | rfl <;> rfl
    · have val : j.val = Y.d+1 := slotY
      have dEq : K.d=Z.d := by
        obtain ⟨B,H,e,_,_,_⟩ := lower
        rw [← e]
        rfl
      let j' := Fin.cast (congrArg Nat.succ dEq.symm) j
      have castHEq (a b : ℕ) (h : a=b) (j : Fin a) : HEq (Fin.cast h j) j := by
        cases h
        rfl
      refine ⟨j',castHEq _ _ _ _,?_⟩
      intro x hx
      let f : Y.Expression := (PacketFormula.base (Fin.last Y.d)).centerSum z p l (p-1)
      have stored : K.instructions[Y.instructions.length]? = some (.absorb f) := by
        rw [section'.2.2.2.2,Wsteps,regularSteps]
        simp only [f,List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self,
          List.cons_append,List.nil_append,List.getElem?_cons_zero]
      have read := (prior.trans section'.2.2.2.1).stored f stored j' val x hx
      rw [Endpoint.inputAt_trans prior section'.2.2.2.1,Function.comp_apply] at read
      exact read

#print axioms projectedSel.physical_selected_section_with_geometry

end Hilbert16.CleanRoom.InductionCases
