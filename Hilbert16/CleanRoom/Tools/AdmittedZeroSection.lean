import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Calculus.RetestStoredRight
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionAnchors
import Hilbert16.CleanRoom.SectionInput
import Hilbert16.CleanRoom.SectionRoom
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AdmittedReplay
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.EmbeddedFreeSteps
import Hilbert16.CleanRoom.Tools.NamedThicknessReplayStart
import Hilbert16.CleanRoom.Tools.PrefixPrimitive
import Hilbert16.CleanRoom.Tools.PromotionSectionIndex
import Hilbert16.CleanRoom.Tools.RetestBackgroundSeries
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.RoomHistory
import Hilbert16.CleanRoom.Transport
/-! # The zero section of an admitted chart is admitted

On a chart which replays the active calculation, store the unit of a
regular width with a moderate unit, select, and take the zero section.
The section replays the section of the original calculation on the same
clock, and its only new store is the stored width. Hence it is a
realization chart of the original section. A power room passes to the
zero section when the removed coordinate of the anchors is smaller than
the next power of the radius.
Source: `05-elimination.tex:593–605,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {P : RealPacketField T F n b}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A position of a chart several operations later is a position of the
earlier chart, the first new operation at the earlier chart, or one of
the further new operations. -/
theorem Endpoint.Earlier.path_mem_of_append {D V : Endpoint source} (h : D.Earlier V) {j : Instruction}
    {js : List Instruction} (ins : V.instructions = D.instructions ++ j :: js)
    {c : Position source (V.n+V.k)} (hc : c ∈ V.path) :
    (∃ c' ∈ D.path, c'.before = c.before ∧ c'.instruction = c.instruction) ∨
      (c.before = D ∧ c.instruction = j) ∨ c.instruction ∈ js := by
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hc
  have beforeV : V.atStep k = c.before := by simp [Endpoint.atStep, hk]
  have instrV : V.instructions[k]? = some c.instruction := by
    rw [Endpoint.instructions, List.getElem?_map, hk]
    rfl
  have len : D.instructions.length = D.path.length := by simp [Endpoint.instructions]
  rcases Nat.lt_or_ge k D.path.length with lt | ge
  · left
    obtain ⟨c',hc'⟩ : ∃ c', D.path[k]? = some c' := ⟨_, List.getElem?_eq_getElem lt⟩
    refine ⟨c', List.mem_of_getElem? hc', ?_, ?_⟩
    · have e1 : D.atStep k = c'.before := by simp [Endpoint.atStep, hc']
      rw [← e1, ← beforeV, h.atStep_lt lt]
    · have instrD : D.instructions[k]? = some c'.instruction := by
        rw [Endpoint.instructions, List.getElem?_map, hc']
        rfl
      rw [ins, List.getElem?_append_left (by rw [len]; exact lt), instrD] at instrV
      exact Option.some.inj instrV
  · right
    rw [ins, List.getElem?_append_right (by rw [len]; exact ge), len] at instrV
    rcases Nat.lt_or_ge D.path.length k with gt | le
    · right
      obtain ⟨i,hi⟩ : ∃ i, k - D.path.length = i + 1 := ⟨k - D.path.length - 1, by omega⟩
      rw [hi, List.getElem?_cons_succ] at instrV
      exact List.mem_of_getElem? instrV
    · left
      have eq : k = D.path.length := by omega
      subst eq
      refine ⟨beforeV.symm.trans h.atStep_length, ?_⟩
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at instrV
      exact instrV.symm

/-- A room with a radius bounded by a fixed multiple of another radius
is a room for the smaller one. -/
theorem RoomIn.of_le_radius {N : ℕ} {a : ℕ → Space N} {ρ ρ' : ℕ → ℝ} {pw : ℕ}
    {slice : ℕ → Set (Space N)} {U : Set (Space N)} (room : RoomIn a ρ pw slice U) {C : ℝ} (hC : 0 < C)
    (le : ∀ᶠ i in atTop, 0 ≤ ρ' i ∧ ρ' i ≤ C * ρ i) : RoomIn a ρ' pw slice U := by
  obtain ⟨c,hc,ev⟩ := room
  refine ⟨c / C ^ pw, div_pos hc (pow_pos hC pw), ?_⟩
  filter_upwards [ev,le] with i hU bound y hy
  apply hU
  refine ⟨?_,hy.2⟩
  have d : dist y (a i) < c / C ^ pw * ρ' i ^ pw := Metric.mem_ball.mp hy.1
  have p1 : ρ' i ^ pw ≤ (C * ρ i) ^ pw := pow_le_pow_left₀ bound.1 bound.2 pw
  have p2 : c / C ^ pw * ρ' i ^ pw ≤ c / C ^ pw * (C * ρ i) ^ pw :=
    mul_le_mul_of_nonneg_left p1 (div_pos hc (pow_pos hC pw)).le
  have p3 : c / C ^ pw * (C * ρ i) ^ pw = c * ρ i ^ pw := by
    rw [mul_pow,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hC.ne')]
  exact Metric.mem_ball.mpr (lt_of_lt_of_le d (p2.trans p3.le))

/-- The power room passes to the zero section when the removed
coordinate of the anchors is below the next power of the radius. -/
theorem SectionOf.room {I J : Endpoint source} (sec : SectionOf I J) {k₀ : ℕ}
    (free : Fin k₀ → Fin I.k) (free' : Fin k₀ → Fin J.k) (hfree : ∀ i, (free' i).val = (free i).val)
    {ρ : ℕ → ℝ} {pw : ℕ}
    (room : RoomIn I.anchors.point ρ pw (frozenSlice free I.anchors.point) I.field.core.realDomain)
    (pos : ∀ᶠ a in atTop, 0 < ρ a) (tends : Tendsto ρ atTop (nhds 0))
    (small : ∀ᶠ a in atTop, ∀ i : Fin (I.n+I.k), i.val = J.n → |I.anchors.point a i| ≤ ρ a ^ (pw+1)) :
    RoomIn J.anchors.point ρ pw (frozenSlice free' J.anchors.point) J.field.core.realDomain := by
  obtain ⟨hn,hk,hd,h,instr⟩ := sec
  have idx : I.indexAt J h = id := SectionOf.index_id ⟨hn,hk,hd,h,instr⟩
  obtain ⟨_,_,_,keep,zero⟩ := Endpoint.restrict_inputAt h instr
  have anchorsEq (a : ℕ) (i : Fin (I.n+I.k)) (j : Fin (J.n+J.k))
      (hij : (i.val < J.n ∧ j.val = i.val) ∨ (J.n < i.val ∧ j.val + 1 = i.val)) :
      I.anchors.point a i = J.anchors.point a j := by
    have e := Endpoint.restrict_anchors h instr a i j hij
    rw [idx] at e
    exact e
  obtain ⟨c,hc,ev⟩ := room
  refine ⟨c / 2, half_pos hc, ?_⟩
  filter_upwards [ev,pos,tends.eventually (gt_mem_nhds (half_pos hc)),small] with a hU hp hlt hsmall y hy
  rw [Endpoint.restrict_room h instr]
  apply hU
  have hy₁ : dist y (J.anchors.point a) < c / 2 * ρ a ^ pw := Metric.mem_ball.mp hy.1
  have radius : 0 < c * ρ a ^ pw := mul_pos hc (pow_pos hp pw)
  have half : c / 2 * ρ a ^ pw < c * ρ a ^ pw := by linarith
  refine ⟨Metric.mem_ball.mpr ((dist_pi_lt_iff radius).mpr fun i => ?_),fun j₀ => ?_⟩
  · rcases lt_trichotomy i.val J.n with lt | eq | gt
    · let j : Fin (J.n+J.k) := ⟨i.val,by omega⟩
      rw [keep y i j (Or.inl ⟨lt,rfl⟩),anchorsEq a i j (Or.inl ⟨lt,rfl⟩)]
      exact lt_of_le_of_lt ((dist_le_pi_dist y (J.anchors.point a) j).trans hy₁.le) half
    · rw [zero y i eq,dist_zero_left,Real.norm_eq_abs]
      calc |I.anchors.point a i| ≤ ρ a ^ (pw+1) := hsmall i eq
        _ = ρ a * ρ a ^ pw := by ring
        _ < c * ρ a ^ pw := mul_lt_mul_of_pos_right (by linarith) (pow_pos hp pw)
    · let j : Fin (J.n+J.k) := ⟨i.val - 1,by omega⟩
      have hj : J.n < i.val ∧ j.val + 1 = i.val := ⟨gt,by simp only [j]; omega⟩
      rw [keep y i j (Or.inr hj),anchorsEq a i j (Or.inr hj)]
      exact lt_of_le_of_lt ((dist_le_pi_dist y (J.anchors.point a) j).trans hy₁.le) half
  · have hj : J.n < (Fin.natAdd I.n (free j₀)).val ∧
        (Fin.natAdd J.n (free' j₀)).val + 1 = (Fin.natAdd I.n (free j₀)).val := by
      simp only [Fin.val_natAdd,hfree]
      omega
    rw [keep y _ _ (Or.inr hj),anchorsEq a _ _ (Or.inr hj)]
    exact hy.2 j₀

namespace Retention

variable {TE TD : Type} {ME KE MD KD l l' dE dD : ℕ}
  {FE : FlagSignature ME KE} {FD : FlagSignature MD KD}
  {YE : Fin (dE+1) → RealPacketField TE FE (l+1) 0}
  {YD : Fin (dD+1) → RealPacketField TD FD (l'+1) 0}
  {BE : PacketRegimeWitness (YE 0).core} {BD : PacketRegimeWitness (YD 0).core}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a realization chart of the ambient calculation, the zero section
after storing the unit of a regular width with a moderate unit and one
selection is a realization chart of the original zero section, on the
same clock read through the selection. Its cuts are those of the chart,
so they keep the retained free inputs in the free room of the section. -/
theorem free_thickness_replay_admitted [flag : Retention.StoreFlag] (calculus : Packages.FormulaPacketClosure source)
    (HE : StageHistory source YE BE) (HD : StageHistory source YD BD)
    (p : Retention HE.endpoint HD.endpoint)
    (okE : ((Move.section l).calculate YE).isSome)
    (SE : RegimeAt ((Move.section l).slots YE okE 0).core ((Move.section l).sample KE BE.point))
    {sub track : ℕ → ℕ} {J : Endpoint source} (adm : p.Admitted sub) (keep : p.KeepsAddedAt J track)
    (w : StageWidth HD.endpoint) (regular : w.Regular HD.endpoint) (paid : w.moderateUnit HD.endpoint) :
    let E := (HE.move (Move.section l) okE SE).endpoint
    ∃ (K U : Endpoint source) (Q : Segment HD.endpoint HD.endpoint K)
      (sec : SectionOf K U) (v : StageWidth K) (u : StageWidth U) (q : Retention E U),
      Q.Plain ∧ Q.Hits ∧ Q.changes = [.store w.unit,.select] ∧
      q.Admitted (sub ∘ Q.index) ∧ q.sameInsertion p ∧ (∀ j, (q.slot j).val = (p.slot j).val) ∧
      q.KeepsAddedAt J (track ∘ Q.index) ∧
      v.Regular K ∧ v.moderateUnit K ∧ u.Regular U ∧ u.moderateUnit U ∧
      HEq v.exponent w.exponent ∧ HEq u.exponent w.exponent ∧
      EqOn (v.current K) (w.current HD.endpoint ∘ Q.atStart) K.field.core.realDomain ∧
      EqOn (u.current U) (v.current K ∘ K.inputAt U sec.2.2.2.1) U.field.core.realDomain ∧
      ((p.ClosedThrough sub false → ¬ (∀ i ∈ HE.endpoint.instructions, i.Front ∨ i = .adjust) →
        q.ClosedThrough (sub ∘ Q.index) false) ∧
       (p.ClosedThroughFront sub false → ¬ (∀ i ∈ HE.endpoint.instructions, i.Front ∨ i = .adjust) →
        q.ClosedThroughFront (sub ∘ Q.index) false)) ∧
      (∃ (adm₀ : Stage.wellFormed HD.endpoint.slots HD.endpoint.anchors w.unit) (ok : (HD.endpoint.history.packet w.unit).isSome)
        (pos : ((HD.endpoint.history.packet w.unit).get ok).Positive) (can : Stage.canStore HD.endpoint.slots HD.endpoint.anchors w.unit ok)
        (t : ℕ → ℕ) (ht : StrictMono t),
        K = (rightStored w.unit adm₀ ok pos can).selectAnchors t ht ∧ Q.index = storeClock w.unit ok can ∘ t ∧
        HEq Q.atStart (@id (Space (HD.endpoint.n + HD.endpoint.k)))) := by
  intro E
  obtain ⟨K,U,Q,sec,v,u,q,plain,hits,changes,_,_,pass,ins,names,room,bg,path,points,added,cutsU,regV,paidV,
    ru,pu,ev,eu,reads,readU,now,first,closure,stored⟩ :=
    named_thickness_replay_start calculus HE HD p okE SE adm.stage adm.passive adm.steps adm.room adm.background
      adm.primitive adm.hits keep adm.cuts w regular
  have prim : ∃ (g : Retention E.first U.first) (a : ℕ → ℕ), g.Primitive a ∧ q.sameInsertion g := by
    have last := HE.move_earlier (Move.section l) okE SE
    have oldFirst : E.first = HE.endpoint.first := last.first_eq.symm
    rw [oldFirst,first]
    obtain ⟨g,a,hg,pg⟩ := adm.primitive
    exact ⟨g,a,hg,⟨pg.1.trans ins.1,pg.2.1.trans ins.2.1,pg.2.2.1,pg.2.2.2.trans ins.2.2.2⟩⟩
  have earlier : HD.endpoint.Earlier U := Q.earlier.trans sec.2.2.2.1
  have insU : U.instructions = HD.endpoint.instructions ++ .absorb w.unit :: [.select, .restrict U.n] := by
    rw [sec.2.2.2.2, ← Q.expands, changes]
    simp [Change.instructions]
  have widths : q.ExtraStoresWidths := by
    intro c hc d n' m' k' f hf name
    rcases earlier.path_mem_of_append insU hc with ⟨c',hc',hb,hi⟩ | ⟨hb,hi⟩ | hi
    · apply Position.storesWidth_of_same hb hi
      apply adm.widths c' hc' f (hi.trans hf)
      rintro ⟨j,hj⟩
      exact name ⟨j,(names j).trans hj⟩
    · rcases c with ⟨b₀,i₀,f₀,s₀⟩
      simp only at hb hi
      subst hb
      exact ⟨w,regular,paid,Or.inl hi⟩
    · rw [hf] at hi
      simp at hi
  have sliceU : U.FirstSlice := adm.slice.of_first_eq first.symm
  exact ⟨K,U,Q,sec,v,u,q,plain,hits,changes,⟨⟨pass,now,room,bg,path,points,prim⟩,widths,cutsU,sliceU⟩,ins,names,added,
    regV,paidV,ru,pu,ev,eu,reads,readU,closure,stored⟩

end Retention

#print axioms Endpoint.Earlier.path_mem_of_append
#print axioms RoomIn.of_le_radius
#print axioms SectionOf.room
#print axioms Retention.free_thickness_replay_admitted

end Hilbert16.CleanRoom
