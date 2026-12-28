import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AmbientProjection
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Calculus.RetestFreeCorrectionCase
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.AlignedRealizationReplay
import Hilbert16.CleanRoom.Tools.AlignedSectionReferences
import Hilbert16.CleanRoom.Tools.AnchorsKeptAlong
import Hilbert16.CleanRoom.Tools.ClosedAddedInputs
import Hilbert16.CleanRoom.Tools.CoarseBlockClauses
import Hilbert16.CleanRoom.Tools.CorrectionsAfterFront
import Hilbert16.CleanRoom.Tools.CutThicknessList
import Hilbert16.CleanRoom.Tools.CutTrace
import Hilbert16.CleanRoom.Tools.CutTraceAdded
import Hilbert16.CleanRoom.Tools.FrontCompositeAlignment
import Hilbert16.CleanRoom.Tools.ReplayInputs
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionAddedTrace
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetestsStagesPrefix
import Hilbert16.CleanRoom.Tools.StageAddedInputs
import Hilbert16.CleanRoom.Tools.StageBlockAnchors
/-! # The added inputs held along the clock of a family

A start holds the inputs which it adds, along the clock of its family, at their
values at every earlier stage after which every correction is late. This passes
to the start of a block cut from it at an earlier stage, on the clock read
through that stage. With the input maps, which keep the first block of
ordinary inputs and every free input, the start of such a block reads its end
exactly along the clock, and so does a segment replayed on a closed start.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:41–44,84–98,383–401,636–656`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The input map of an earlier stage keeps the first `e` ordinary inputs. -/
def Endpoint.KeepsFirstInputs (D E : Endpoint source) (h : D.Earlier E) (e : ℕ) : Prop :=
  ∀ (x : Space (E.n+E.k)) (l : Fin D.n) (l' : Fin E.n), l'.val = l.val → l.val < e →
    D.inputAt E h x (Fin.castAdd D.k l) = x (Fin.castAdd E.k l')

theorem Endpoint.KeepsFirstInputs.congr {D E D' E' : Endpoint source} {h : D.Earlier E} {e : ℕ}
    (p : D.KeepsFirstInputs E h e) (e₀ : D = D') (e₁ : E = E') (h' : D'.Earlier E') :
    D'.KeepsFirstInputs E' h' e := by
  subst e₀ e₁
  exact p

/-- Through a run of stages whose interchanges fix the first `e` ordinary
coordinates, the input map keeps them. -/
theorem Endpoint.firstInputs_steps (E : Endpoint source) {e p : ℕ} :
    ∀ (d : ℕ) (hq : p + d ≤ E.path.length),
    (∀ c, p ≤ c → c ≤ p + d → e ≤ (E.atStep c).n) →
    (∀ c i, p ≤ c → c < p + d → E.instructions[c]? = some i →
      ∀ {N : ℕ} (b' c' : Space N) (L' : Space N ≃L[ℝ] Space N), i = .affine b' c' L' →
        ∀ j' : Fin N, j'.val < e → b' j' = c' j' ∧ ∀ x, L' x j' = x j') →
    (E.atStep p).KeepsFirstInputs (E.atStep (p+d)) (E.atStep_mono (Nat.le_add_right p d) hq) e
  | 0, _, _, _ => fun x l l' hl _ => by
    change (E.atStep p).inputAt (E.atStep p) _ x (Fin.castAdd _ l) = x (Fin.castAdd _ l')
    rw [Endpoint.inputAt_refl]
    exact congrArg x (Fin.ext (by simp [hl]))
  | d+1, hq, size, fixes => by
    have prev := Endpoint.firstInputs_steps E d (by omega) (fun c h₁ h₂ => size c h₁ (by omega))
      (fun c i h₁ h₂ => fixes c i h₁ (by omega))
    have lt : p + d < E.path.length := by omega
    have bound : p + d < E.instructions.length := by simpa [Endpoint.instructions] using lt
    have read : E.instructions[p+d]? = some (E.instructions[p+d]'bound) := List.getElem?_eq_getElem bound
    have act := E.each_actual (p+d) _ read
    have g₁ : (E.atStep p).Earlier (E.atStep (p+d)) := E.atStep_mono (Nat.le_add_right p d) (by omega)
    have g₂ : (E.atStep (p+d)).Earlier (E.atStep (p+d+1)) := E.atStep_mono (Nat.le_succ (p+d)) lt
    have sz := size (p+d) (by omega) (by omega)
    have comp : (E.atStep p).KeepsFirstInputs (E.atStep (p+d+1)) (g₁.trans g₂) e := by
      intro x l l' hl small
      let l₁ : Fin (E.atStep (p+d)).n := ⟨l.val, by omega⟩
      rw [Endpoint.inputAt_trans g₁ g₂, Function.comp_apply, prev _ l l₁ rfl small]
      exact act.firstInputs (fixes (p+d) _ (by omega) (by omega) read) g₂ x l₁ l' hl small
    exact comp

/-- Along a replay with quiet selections and cuts, the input map of the
replaying chart keeps the inputs which its retention adds. -/
theorem Retention.CutTrace.keepsFirstInputs {E D E' D' : Endpoint source} {p : Retention E D}
    {r : Retention E' D'} {is js : List Instruction} (h : p.CutTrace r is js) :
    D.KeepsFirstInputs D' h.earlier.2 (D.n - E.n) := by
  have hD : D.Earlier D' := h.earlier.2
  have len : D'.path.length = D.path.length + js.length := by
    have := congrArg List.length h.instructions.1
    simpa [Endpoint.instructions] using this
  have full := D'.firstInputs_steps (p := D.path.length) (e := D.n - E.n)
    (D'.path.length - D.path.length) (by omega)
    (fun c h₁ h₂ => (h.added_at c h₁ (by omega)).1)
    (fun c i h₁ h₂ read => (h.added_at c h₁ (by omega)).2 i read)
  exact full.congr hD.atStep_length (by rw [Nat.add_sub_cancel' (by omega), D'.atStep_length]) _

/-- A pairing whose operations keep the first block of ordinary inputs keeps
them in the input map from a stage which holds them. -/
theorem Endpoint.keepsFirstInputs_of_keeps {U W' : Endpoint source}
    (keep : ∀ q ∈ W'.path, KeepsFirst (W'.n - U.n) q.instruction) {p : ℕ}
    (hp : W'.n - U.n ≤ (W'.atStep p).n) (hpW : p ≤ W'.path.length) :
    (W'.atStep p).KeepsFirstInputs W' (W'.atStep_earlier p) (W'.n - U.n) := by
  have full := W'.firstInputs_steps (p := p) (e := W'.n - U.n) (W'.path.length - p) (by omega)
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
  exact full.congr rfl (by rw [Nat.add_sub_cancel' hpW, W'.atStep_length]) _

/-- The added inputs of the anchors are kept along the subsequence: on the
ordinary inputs outside the retained ones, and on the free inputs outside the
old ones. -/
theorem Endpoint.added_along {Y W W' : Endpoint source} {h : W.Earlier W'} (g : Retention Y W)
    (inputs : W.KeepsFirstInputs W' h (W.n - Y.n)) {σ : ℕ → ℕ}
    (anchors : W.AddedAlong W' h (W.n - Y.n) g.freshFree σ) (passive : g.Passive) (size : W.n - Y.n ≤ W'.n) :
    ∀ᶠ a in atTop,
      (∀ i, i ∉ range g.ordinary → W.inputAt W' h (W'.anchors.point (σ a)) (Fin.castAdd W.k i) =
        W.anchors.point (W.indexAt W' h (σ a)) (Fin.castAdd W.k i)) ∧
      ∀ i, i ∉ range g.free → W.inputAt W' h (W'.anchors.point (σ a)) (Fin.natAdd W.n i) =
        W.anchors.point (W.indexAt W' h (σ a)) (Fin.natAdd W.n i) := by
  obtain ⟨hk,-⟩ := Endpoint.inputAt_free h
  filter_upwards [anchors] with a ⟨o, f⟩
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have small : i.val < W.n - Y.n := (passive.ordinary_not_range i).mp hi
    let i' : Fin W'.n := ⟨i.val,by omega⟩
    rw [inputs _ i i' rfl small, o i i' rfl small]
  · have fresh : i.val ∈ g.freshFree := fun j hj => hi ⟨j,Fin.ext hj⟩
    let i' : Fin W'.k := ⟨i.val,hk ▸ i.isLt⟩
    rw [Endpoint.inputAt_free_at h _ i i' rfl, f i i' rfl fresh]

/-- The clause read at a stage which holds the start's end inputs: the start of
a block cut at an earlier stage holds its added inputs along the clock read
through that stage. -/
theorem Retention.LateAddedAlong.prefix {Z I V Y W W' : Endpoint source} {B : Segment Z I V}
    {Q : Segment Y W W'} {clock : ℕ → ℕ} (h : B.retention.LateAddedAlong clock) (hW : W.Earlier I)
    (hY : Y.Earlier Z) (ins : B.retention.sameInsertion Q.retention)
    (after : ∀ c, W.path.length ≤ c → I.instructions[c]? = some .adjust → I.LateAt c) :
    Q.retention.LateAddedAlong (W.indexAt I hW ∘ clock) := by
  intro W₀ h₀ late₀
  have hI : W₀.Earlier I := h₀.trans hW
  have lateI : ∀ c, W₀.path.length ≤ c → I.instructions[c]? = some .adjust → I.LateAt c := by
    intro c hc adj
    by_cases lt : c < W.path.length
    · have hcW : W.instructions[c]? = some .adjust := by
        rw [← adj, ← hW.instructions_eq, List.getElem?_take_of_lt lt]
      exact (late₀ c hc hcW).of_earlier hW lt
    · exact after c (by omega) adj
  obtain ⟨_, hkY⟩ := hY.counts
  obtain ⟨_, hkW⟩ := hW.counts
  obtain ⟨_, hk₀⟩ := h₀.counts
  have size : W.n - Y.n = I.n - Z.n := ins.2.2.2
  have fresh : Q.retention.freshFree = B.retention.freshFree := fresh_eq_of_heq hkY hkW ins.2.1
  filter_upwards [h W₀ hI lateI, h W hW after] with a ⟨o₀, f₀⟩ ⟨o, f⟩
  have idx : W₀.indexAt I hI (clock a) = W₀.indexAt W h₀ ((W.indexAt I hW ∘ clock) a) := by
    rw [Endpoint.indexAt_trans h₀ hW]
    rfl
  refine ⟨fun l l' hl small => ?_, fun j j' hj fr => ?_⟩
  · have lI : l.val < I.n := by omega
    let l₁ : Fin I.n := ⟨l.val, lI⟩
    have e₁ := o l' l₁ (by simp [l₁, hl]) (by omega)
    have e₀ := o₀ l l₁ rfl (by omega)
    rw [← idx]
    exact e₁.symm.trans e₀
  · rw [fresh] at fr
    let j₁ : Fin I.k := ⟨j.val, by have := j.isLt; omega⟩
    have e₁ := f j' j₁ (by simp [j₁, hj]) (by rw [hj]; exact fr)
    have e₀ := f₀ j j₁ rfl fr
    rw [← idx]
    exact e₁.symm.trans e₀

/-- A block cut from a start reads its end exactly along a subsequence, when its
old start reads the partner stage exactly, the comparison of the partner
stage starts, and the block holds its added inputs along the subsequence. -/
theorem Segment.anchorsKeptAlong_of_added {Y U W W' : Endpoint source} (hY : Y.Earlier U)
    (Q : Segment Y W W') (g : Retention U W') {s : ℕ → ℕ} (start : g.Starts s)
    (kept : Y.AnchorsKept U hY)
    (maps : g.AlongFree (fun x => Q.retention.project (W.inputAt W' Q.earlier x) =
      Y.inputAt U hY (g.project x)))
    (inputs : W.KeepsFirstInputs W' Q.earlier (W.n - Y.n)) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (anchors : W.AddedAlong W' Q.earlier (W.n - Y.n) Q.retention.freshFree σ) (size : W.n - Y.n ≤ W'.n)
    (passive : Q.retention.Passive) : W.AnchorsKeptAlong W' Q.earlier σ := by
  have ret := Q.retained_anchorsKept hY g start kept maps
  filter_upwards [hσ.eventually ret, Endpoint.added_along Q.retention inputs anchors passive size]
    with a r ⟨o, f⟩
  exact Q.retention.eq_of_project_eq r o f

/-- The free inputs of the section pulled back through a block which reads its
end exactly along a subsequence of the section's indices. -/
theorem Segment.aligned_section_free_along {X I V J : Endpoint source} (B : Segment X I V)
    (sec : SectionOf V J) {σ : ℕ → ℕ}
    (aligned : I.AnchorsKeptAlong V B.earlier (V.indexAt J sec.2.2.2.1 ∘ σ)) :
    ∀ᶠ a in atTop, ∀ j : Fin I.k,
      I.field.freeInput (I.anchors.point (I.indexAt J (B.earlier.trans sec.2.2.2.1) (σ a))) j =
        J.field.freeInput (J.anchors.point (σ a)) (Fin.cast (B.sameFree.trans sec.2.1) j) := by
  filter_upwards [aligned] with a fixed j
  have fixed' : I.inputAt V B.earlier (V.anchors.point (V.indexAt J sec.2.2.2.1 (σ a))) =
      I.anchors.point (I.indexAt V B.earlier (V.indexAt J sec.2.2.2.1 (σ a))) := fixed
  change I.anchors.point (I.indexAt J (B.earlier.trans sec.2.2.2.1) (σ a)) (Fin.natAdd I.n j) = _
  rw [Endpoint.indexAt_trans B.earlier sec.2.2.2.1,Function.comp_apply,← fixed',B.earlier.read_free B.sameFree]
  let l := Fin.natAdd J.n (Fin.cast (B.sameFree.trans sec.2.1) j)
  have same : sec.inclusion l = Fin.natAdd V.n (Fin.cast B.sameFree j) := by
    change sec.inclusion (Fin.natAdd J.n (Fin.cast (B.sameFree.trans sec.2.1) j)) = _
    rw [SectionOf.inclusion,Fin.addCases_right,Fin.cast_cast] <;> rfl
  rw [← same]
  exact sec.anchor_inclusion (σ a) l

/-- `Retention.aligned_on_block` along a subsequence of the later chart's
indices: the replayed start reads the end of the block's start exactly along
it, when the inputs which the block adds pass along it. -/
theorem Retention.aligned_on_block_along {X I E J K : Endpoint source} (W : Segment X I E)
    (aligned : W.ReferenceAligned) {p : Retention E K} {s : ℕ → ℕ} (starts : p.Starts s)
    (hs : Tendsto s atTop atTop) {q : Retention I J} {t : ℕ → ℕ} (qs : q.Starts t) (passive : q.Passive)
    (later : J.Earlier K)
    (clock : ∀ᶠ a in atTop, t (J.indexAt K later a) = I.indexAt E W.earlier (s a))
    (maps : p.AlongFree fun z => q.project (J.inputAt K later z) = I.inputAt E W.earlier (p.project z))
    (inputs : J.KeepsFirstInputs K later (J.n - I.n)) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (anchors : J.AddedAlong K later (J.n - I.n) q.freshFree σ) (size : J.n - I.n ≤ K.n) :
    J.AnchorsKeptAlong K later σ := by
  have al : ∀ᶠ a in atTop, I.inputAt E W.earlier (E.anchors.point a) =
      I.anchors.point (I.indexAt E W.earlier a) := aligned
  have lateJ : Tendsto (J.indexAt K later) atTop atTop :=
    (Endpoint.indexAt_strictMono later).tendsto_atTop
  have whole : ∀ᶠ a in atTop, q.project (J.inputAt K later (K.anchors.point a)) =
      q.project (J.anchors.point (J.indexAt K later a)) := by
    filter_upwards [maps K.anchors, starts.project_anchors, clock, hs.eventually al,
      lateJ.eventually qs.project_anchors] with a near hp hc hal hq
    have admitted : p.FreeAdmitted (K.anchors.point a) := by
      unfold Retention.FreeAdmitted
      rw [hp]
      exact ((E.field.core.real_domain_product _).mp (E.anchors.admissible _)).2
    rw [(near admitted).self_of_nhds, hp, hal, hq, hc]
  filter_upwards [hσ.eventually whole, Endpoint.added_along q inputs anchors passive size] with a proj ⟨o, f⟩
  exact q.point_eq_of_project_added passive proj (fun l hl => o l ((passive.ordinary_not_range l).mpr hl))
    (fun j hj => f j hj)

#print axioms Endpoint.firstInputs_steps
#print axioms Retention.CutTrace.keepsFirstInputs
#print axioms Endpoint.keepsFirstInputs_of_keeps
#print axioms Endpoint.added_along
#print axioms Retention.LateAddedAlong.prefix
#print axioms Segment.anchorsKeptAlong_of_added
#print axioms Segment.aligned_section_free_along
#print axioms Retention.aligned_on_block_along

end Hilbert16.CleanRoom
