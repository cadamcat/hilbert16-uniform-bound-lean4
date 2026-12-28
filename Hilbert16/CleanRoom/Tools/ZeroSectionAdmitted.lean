import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Calculus.RetestStoredRight
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.AdmittedZeroSection
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CompletedComparedSection
import Hilbert16.CleanRoom.Tools.ReplayInputs
import Hilbert16.CleanRoom.Tools.ReplayRoom
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.UniversalCoarse
import Hilbert16.CleanRoom.Tools.ZeroSectionWidth
import Hilbert16.CleanRoom.Transport
import Hilbert16.CleanRoom.WidthScale
/-! # The zero section of a realization chart, with its width

On a realization chart of the ambient calculation whose regular width is
comparable with a floor and has a power room, store the unit of the
width, select, and take the zero section. The section is a realization
chart of the original zero section on the same clock read through the
selection, the width read at the section stays comparable with the floor,
and the power room passes to the section, when the input removed by the
section is below the next power of the width at the anchors.
Source: `05-elimination.tex:593–605,870–874,996–1008`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {P : RealPacketField T F n b}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A logarithmic comparison read along a cofinal sequence of indices. -/
theorem ComparableLogs.comp_tendsto {f δ : ℕ → ℝ} (h : ComparableLogs f δ) {s : ℕ → ℕ}
    (hs : Tendsto s atTop atTop) : ComparableLogs (f ∘ s) (δ ∘ s) := by
  obtain ⟨c,K,hc,hK,ev⟩ := h
  exact ⟨c,K,hc,hK,hs.eventually ev⟩

/-- A chart move is neither a store nor a selection. -/
theorem Move.instruction_ne {n' l : ℕ} {b' : Space n'} {c : Space l} (M : Move b' c) :
    (∀ (d n m k : ℕ) (φ : PacketFormula d n m k), M.instruction ≠ .absorb φ) ∧ M.instruction ≠ .select := by
  cases M <;> simp [Move.instruction]

/-- A store and a selection keep the number of ordinary inputs. -/
theorem ActualStep.ordinary_eq {U V : Endpoint source} {j : Instruction} (act : ActualStep U V j)
    (kind : (∃ (d n' m' k' : ℕ) (φ : PacketFormula d n' m' k'), j = .absorb φ) ∨ j = .select) :
    U.n = V.n := by
  cases act with
  | absorb => rfl
  | select => rfl
  | move U M ok points =>
    obtain ⟨notStore,notSelect⟩ := Move.instruction_ne M
    rcases kind with ⟨d,n',m',k',φ,e⟩ | e
    · exact absurd e (notStore d n' m' k' φ)
    · exact absurd e notSelect
  | solve => simp at kind
  | adjust => simp at kind
  | narrow => simp at kind

/-- A store followed by a selection consists of two actual operations. -/
theorem Endpoint.store_select_steps {D K : Endpoint source} (h : D.Earlier K)
    {d n' m' k' : ℕ} (φ : PacketFormula d n' m' k')
    (ins : K.instructions = D.instructions ++ [.absorb φ, .select]) :
    ∃ (H : Endpoint source) (hDH : D.Earlier H) (hHK : H.Earlier K),
      ActualStep D H (.absorb φ) ∧ ActualStep H K .select := by
  have lenD : D.instructions.length = D.path.length := by simp [Endpoint.instructions]
  have lenK : K.path.length = D.path.length + 2 := by
    have e := congrArg List.length ins
    simp only [Endpoint.instructions, List.length_map, List.length_append, List.length_cons,
      List.length_nil] at e
    omega
  let H := K.atStep (D.path.length + 1)
  have hDH : D.Earlier H := h.atStep_after (by rw [lenD]; omega) (by omega)
  have hHK : H.Earlier K := K.atStep_earlier _
  have insH : H.instructions = D.instructions ++ [.absorb φ] := by
    change (K.atStep (D.path.length + 1)).instructions = _
    rw [K.atStep_instructions (by omega),ins,List.take_append,
      List.take_of_length_le (by omega),show D.path.length + 1 - D.instructions.length = 1 by omega]
    rfl
  have insK : K.instructions = H.instructions ++ [.select] := by
    rw [insH,ins]
    simp
  exact ⟨H,hDH,hHK,hDH.actual_single insH,hHK.actual_single insK⟩

/-- Across a store and a selection, the ordinary inputs of the anchors are
those of the earlier chart, read on its index map. -/
theorem Endpoint.store_select_anchors {D K : Endpoint source} (h : D.Earlier K)
    {d n' m' k' : ℕ} (φ : PacketFormula d n' m' k')
    (ins : K.instructions = D.instructions ++ [.absorb φ, .select]) :
    D.n = K.n ∧ ∀ (a : ℕ) (i : Fin D.n) (i' : Fin K.n), i'.val = i.val →
      K.anchors.point a (Fin.castAdd K.k i') = D.anchors.point (D.indexAt K h a) (Fin.castAdd D.k i) := by
  obtain ⟨H,hDH,hHK,act₁,act₂⟩ := Endpoint.store_select_steps h φ ins
  have n₁ : D.n = H.n := act₁.ordinary_eq (.inl ⟨d,n',m',k',φ,rfl⟩)
  have n₂ : H.n = K.n := act₂.ordinary_eq (.inr rfl)
  refine ⟨n₁.trans n₂,fun a i i' hii => ?_⟩
  let iH : Fin H.n := ⟨i.val,by omega⟩
  have e₂ := act₂.firstAnchors trivial (e := H.n) (fun _ _ _ bad => by cases bad) hHK a iH i' hii iH.isLt
  have e₁ := act₁.firstAnchors trivial (e := D.n) (fun _ _ _ bad => by cases bad) hDH
    (H.indexAt K hHK a) i iH rfl i.isLt
  rw [e₂,e₁]
  have tr : D.indexAt K h = D.indexAt H hDH ∘ H.indexAt K hHK := Endpoint.indexAt_trans hDH hHK
  rw [tr,Function.comp_apply]

/-- A store and a selection carry the power room about the anchors to the
later chart, on its index map. -/
theorem Endpoint.store_select_room {D K : Endpoint source} (h : D.Earlier K)
    {d n' m' k' : ℕ} (φ : PacketFormula d n' m' k')
    (ins : K.instructions = D.instructions ++ [.absorb φ, .select])
    {k₀ : ℕ} (free : Fin k₀ → Fin D.k) (free' : Fin k₀ → Fin K.k) (hfree : ∀ i, (free' i).val = (free i).val)
    {ρ : ℕ → ℝ} {pw : ℕ}
    (room : RoomIn D.anchors.point ρ pw (frozenSlice free D.anchors.point) D.field.core.realDomain)
    (unit : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1) :
    RoomIn K.anchors.point (ρ ∘ D.indexAt K h) pw (frozenSlice free' K.anchors.point) K.field.core.realDomain := by
  obtain ⟨H,hDH,hHK,act₁,act₂⟩ := Endpoint.store_select_steps h φ ins
  obtain ⟨kH,_⟩ := Endpoint.inputAt_free hDH
  let freeH : Fin k₀ → Fin H.k := fun i => Fin.cast kH (free i)
  have roomH := act₁.room trivial free freeH (fun _ => rfl) room unit hDH
  have unitH : ∀ᶠ i in atTop, 0 ≤ (ρ ∘ D.indexAt H hDH) i ∧ (ρ ∘ D.indexAt H hDH) i ≤ 1 :=
    (Endpoint.indexAt_strictMono hDH).tendsto_atTop.eventually unit
  have roomK := act₂.room trivial freeH free' (fun i => hfree i) roomH unitH hHK
  have tr : D.indexAt K h = D.indexAt H hDH ∘ H.indexAt K hHK := Endpoint.indexAt_trans hDH hHK
  rw [tr]
  exact roomK

namespace Retention

variable {TE TD : Type} {ME KE MD KD l l' dE dD : ℕ}
  {FE : FlagSignature ME KE} {FD : FlagSignature MD KD}
  {YE : Fin (dE+1) → RealPacketField TE FE (l+1) 0}
  {YD : Fin (dD+1) → RealPacketField TD FD (l'+1) 0}
  {BE : PacketRegimeWitness (YE 0).core} {BD : PacketRegimeWitness (YD 0).core}

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a realization chart of the ambient calculation whose regular width
is comparable with a floor and has a power room, the zero section after
storing the unit of the width and one selection is a realization chart of
the original zero section. The width read at the section is comparable with
the floor on the clock read through the selection and has the same power
room, when the input removed by the section is below the next power of the
width at the anchors. -/
theorem free_thickness_zero_admitted [flag : Retention.StoreFlag] (calculus : Packages.FormulaPacketClosure source)
    (HE : StageHistory source YE BE) (HD : StageHistory source YD BD)
    (p : Retention HE.endpoint HD.endpoint)
    (okE : ((Move.section l).calculate YE).isSome)
    (SE : RegimeAt ((Move.section l).slots YE okE 0).core ((Move.section l).sample KE BE.point))
    {sub track : ℕ → ℕ} {J : Endpoint source} (adm : p.Admitted sub) (keep : p.KeepsAddedAt J track)
    (w : StageWidth HD.endpoint) (regular : w.Regular HD.endpoint) (paid : w.moderateUnit HD.endpoint)
    {σ : ℕ → ℝ} (comparable : ComparableLogs (w.current HD.endpoint ∘ HD.endpoint.anchors.point) σ)
    {pw : ℕ} (hpw : 1 ≤ pw) {k₀ : ℕ} (free : Fin k₀ → Fin HD.endpoint.k)
    (room : RoomIn HD.endpoint.anchors.point (w.current HD.endpoint ∘ HD.endpoint.anchors.point) pw
      (frozenSlice free HD.endpoint.anchors.point) HD.endpoint.field.core.realDomain)
    (small : ∀ᶠ a in atTop, ∀ i : Fin HD.endpoint.n, i.val + 1 = HD.endpoint.n →
      |HD.endpoint.anchors.point a (Fin.castAdd HD.endpoint.k i)| ≤
        w.current HD.endpoint (HD.endpoint.anchors.point a) ^ (pw+1)) :
    let E := (HE.move (Move.section l) okE SE).endpoint
    ∃ (K U : Endpoint source) (Q : Segment HD.endpoint HD.endpoint K)
      (sec : SectionOf K U) (v : StageWidth K) (u : StageWidth U) (q : Retention E U),
      Q.Plain ∧ Q.Hits ∧ Q.changes = [.store w.unit,.select] ∧ HD.endpoint.n = K.n ∧
      q.Admitted (sub ∘ Q.index) ∧ q.sameInsertion p ∧ (∀ j, (q.slot j).val = (p.slot j).val) ∧
      q.KeepsAddedAt J (track ∘ Q.index) ∧ u.Regular U ∧ u.moderateUnit U ∧
      HEq u.exponent w.exponent ∧
      v.Regular K ∧ v.moderateUnit K ∧ HEq v.exponent w.exponent ∧
      EqOn (v.current K) (w.current HD.endpoint ∘ Q.atStart) K.field.core.realDomain ∧
      EqOn (u.current U) (v.current K ∘ K.inputAt U sec.2.2.2.1) U.field.core.realDomain ∧
      ComparableLogs (u.current U ∘ U.anchors.point) (σ ∘ Q.index) ∧
      EqOn (u.current U) (w.current HD.endpoint ∘ HD.endpoint.inputAt U (Q.earlier.trans sec.2.2.2.1))
        U.field.core.realDomain ∧
      ((p.ClosedThrough sub false → ¬ (∀ i ∈ HE.endpoint.instructions, i.Front ∨ i = .adjust) →
        q.ClosedThrough (sub ∘ Q.index) false) ∧
       (p.ClosedThroughFront sub false → ¬ (∀ i ∈ HE.endpoint.instructions, i.Front ∨ i = .adjust) →
        q.ClosedThroughFront (sub ∘ Q.index) false)) ∧
      (∃ (adm₀ : Stage.wellFormed HD.endpoint.slots HD.endpoint.anchors w.unit) (ok : (HD.endpoint.history.packet w.unit).isSome)
        (pos : ((HD.endpoint.history.packet w.unit).get ok).Positive) (can : Stage.canStore HD.endpoint.slots HD.endpoint.anchors w.unit ok)
        (t : ℕ → ℕ) (ht : StrictMono t),
        K = (rightStored w.unit adm₀ ok pos can).selectAnchors t ht ∧ Q.index = storeClock w.unit ok can ∘ t ∧
        HEq Q.atStart (@id (Space (HD.endpoint.n + HD.endpoint.k)))) ∧
      ∃ free' : Fin k₀ → Fin U.k, (∀ j, (free' j).val = (free j).val) ∧
        RoomIn U.anchors.point (u.current U ∘ U.anchors.point) pw
          (frozenSlice free' U.anchors.point) U.field.core.realDomain := by
  intro E
  obtain ⟨K,U,Q,sec,v,u,q,plain,hits,changes,qadm,ins,names,added,regV,pv,ru,pu,ev,eu,reads,readU,closure,stored⟩ :=
    free_thickness_replay_admitted calculus HE HD p okE SE adm keep w regular paid
  have insK : K.instructions = HD.endpoint.instructions ++ [.absorb w.unit,.select] := by
    rw [← Q.expands,changes]
    simp [Change.instructions]
  obtain ⟨sameN,coords⟩ := Endpoint.store_select_anchors Q.earlier w.unit insK
  have index : Q.index = HD.endpoint.indexAt K Q.earlier := by
    funext a
    simp only [Segment.index,plain.2,id_eq]
  have strict : StrictMono Q.index := hits.strict
  have widthK (a : ℕ) : v.current K (K.anchors.point a) = w.current HD.endpoint (HD.endpoint.anchors.point (Q.index a)) := by
    have hit := hits.exact_hit a
    unfold Segment.input at hit
    rw [plain.1,Retention.identity_project] at hit
    rw [reads (K.anchors.admissible a),Function.comp_apply,hit]
  have widthFun : v.current K ∘ K.anchors.point = (w.current HD.endpoint ∘ HD.endpoint.anchors.point) ∘ Q.index :=
    funext widthK
  have comparableK : ComparableLogs (v.current K ∘ K.anchors.point) (σ ∘ Q.index) := by
    rw [widthFun]
    exact comparable.comp_tendsto strict.tendsto_atTop
  have smallK : ∀ᶠ a in atTop, ∀ i : Fin (K.n+K.k), i.val = U.n →
      |K.anchors.point a i| ≤ v.current K (K.anchors.point a) ^ (pw+1) := by
    have hn : K.n = U.n + 1 := sec.1
    filter_upwards [strict.tendsto_atTop.eventually small] with a ha i hi
    let i' : Fin K.n := ⟨U.n,by omega⟩
    let iD : Fin HD.endpoint.n := ⟨U.n,by omega⟩
    have hi' : i = Fin.castAdd K.k i' := Fin.ext hi
    rw [hi',coords a iD i' rfl,widthK a,← index]
    exact ha iD (by change U.n + 1 = HD.endpoint.n; omega)
  have unitV : ∀ᶠ a in atTop, 0 < v.current K (K.anchors.point a) ∧ v.current K (K.anchors.point a) ≤ 1 :=
    regV.vanishes.1.and (regV.vanishes.2.eventually (ge_mem_nhds one_pos))
  have squareK : ∀ᶠ a in atTop, ∀ i : Fin (K.n+K.k), i.val = U.n →
      |K.anchors.point a i| ≤ v.current K (K.anchors.point a) ^ 2 := by
    filter_upwards [smallK,unitV] with a ha hu i hi
    exact (ha i hi).trans (pow_le_pow_of_le_one hu.1.le hu.2 (by omega))
  have unitD : ∀ᶠ a in atTop, 0 ≤ (w.current HD.endpoint ∘ HD.endpoint.anchors.point) a ∧ (w.current HD.endpoint ∘ HD.endpoint.anchors.point) a ≤ 1 :=
    (regular.vanishes.1.and (regular.vanishes.2.eventually (ge_mem_nhds one_pos))).mono fun _ h => ⟨h.1.le,h.2⟩
  obtain ⟨kK,_⟩ := Endpoint.inputAt_free Q.earlier
  let freeK : Fin k₀ → Fin K.k := fun i => Fin.cast kK (free i)
  have roomK : RoomIn K.anchors.point (v.current K ∘ K.anchors.point) pw
      (frozenSlice freeK K.anchors.point) K.field.core.realDomain := by
    have r := Endpoint.store_select_room Q.earlier w.unit insK free freeK (fun _ => rfl) room unitD
    rw [widthFun,index]
    exact r
  let freeU : Fin k₀ → Fin U.k := fun i => Fin.cast sec.2.1 (freeK i)
  have compU := sec.comparable calculus regV readU squareK comparableK
  have roomU := sec.width_room calculus regV readU freeK freeU (fun _ => rfl) hpw roomK smallK
  have readHD : EqOn (u.current U)
      (w.current HD.endpoint ∘ HD.endpoint.inputAt U (Q.earlier.trans sec.2.2.2.1)) U.field.core.realDomain := by
    intro x hx
    have inK := sec.2.2.2.1.inside _ hx
    have e := Endpoint.inputAt_trans Q.earlier sec.2.2.2.1
    rw [readU hx,Function.comp_apply,reads inK,e]
    rfl
  exact ⟨K,U,Q,sec,v,u,q,plain,hits,changes,sameN,qadm,ins,names,added,ru,pu,eu,regV,pv,ev,reads,readU,compU,readHD,
    closure,stored,freeU,fun _ => rfl,roomU⟩

end Retention

#print axioms ComparableLogs.comp_tendsto
#print axioms ActualStep.ordinary_eq
#print axioms Endpoint.store_select_steps
#print axioms Endpoint.store_select_anchors
#print axioms Endpoint.store_select_room
#print axioms Retention.free_thickness_zero_admitted

end Hilbert16.CleanRoom
