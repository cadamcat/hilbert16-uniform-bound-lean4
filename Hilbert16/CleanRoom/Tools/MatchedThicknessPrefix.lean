import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InsertionIndex
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.AnchoredChargeCompose
import Hilbert16.CleanRoom.Tools.ConcatenatedThickness
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.DirectPromotionCharges
import Hilbert16.CleanRoom.Tools.FixedRegularContinuation
import Hilbert16.CleanRoom.Tools.FixedRegularMatchedCut
import Hilbert16.CleanRoom.Tools.MatchedCutWidth
import Hilbert16.CleanRoom.Tools.MatchedLastCoordinate
import Hilbert16.CleanRoom.Tools.MatchedRegularWidth
import Hilbert16.CleanRoom.Tools.PreparedThicknessData
import Hilbert16.CleanRoom.Tools.PreparedThicknessReadings
import Hilbert16.CleanRoom.Tools.RegularContinuationReceipt
import Hilbert16.CleanRoom.Tools.RestrictionReplayFields
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.SingleThicknessAssembly
import Hilbert16.CleanRoom.Tools.SingleThicknessCharges
import Hilbert16.CleanRoom.Tools.SingleThicknessInputMap
import Hilbert16.CleanRoom.Tools.StoredExactWidthRoom
import Hilbert16.CleanRoom.WidthScale
import Hilbert16.FlagSequences.ExponentTransport
/-! # The common initial prefix of the simple-thickness family

The regular block and its reference clock are fixed first. Complete
its ordinary retest, store the arbitrary regular multiplier and
cut its common width-reading room. All independent expressions,
visible leading powers and transverse negligibility are then
read before any thickness or accuracy is chosen.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:636–685,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X W J : Endpoint source}

namespace Retention

/-- The selected start has its passive retained ordinary positions. -/
theorem Starts.passive_block {p : Retention X J} {t : ℕ → ℕ} (h : p.Starts t) : p.Passive := by
  rcases h with ⟨eq,hp,_⟩ | ⟨chron,_⟩
  · subst J
    obtain rfl := eq_of_heq hp
    refine ⟨fun i => by simp [Retention.identity],?_⟩
    intro j h
    exact (h ⟨j,rfl⟩).elim
  · exact chron.2.1

end Retention

namespace InductionCases

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The matched regular prefix chooses a named exact width and its
actual power room. The original active boundary and all the added
input positions are retained by the intervening reading changes. -/
theorem matched_thickness_prefix_of_receipt
    (calculus : Packages.FormulaPacketClosure source)
    (B : Segment X X W) (L : Layout B 0 0) (i : Fin (X.d+1)) (δ : NumericalWidth)
    (prepared : PreparedThicknessReadings i δ B L)
    (p : Retention X J) (t v : ℕ → ℕ) (start : p.LiteralStart t) (hv : StrictMono v) (clock : t = B.index ∘ v)
    (w : StageWidth J) (reg : w.Regular J) (paid : w.moderateUnit J)
    (lower : ∀ nz : ¬ (X.slots i).core.tree.array.IsZero, ∃ N : ℕ,
      ∀ᶠ a in atTop, w.current J (J.anchors.point a) ^ N ≤ X.leadingSize i nz (t a))
    (small : ∀ (l : ℕ) (dim : W.n = l+1) (M : ℕ), ∀ᶠ a in atTop,
      |W.anchors.point (v a) (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l)))| ≤ w.current J (J.anchors.point a) ^ M)
    (pw : ℕ) (room : RoomIn J.anchors.point (w.current J ∘ J.anchors.point) pw
      (frozenSlice p.free J.anchors.point) J.field.core.realDomain)
    (receipt : RegularContinuationReceipt B p (w.current J ∘ J.anchors.point)) :
    ∃ (K U : Endpoint source) (C : Segment X J K) (S : Segment K K U)
      (g : Retention W K) (s : ℕ → ℕ) (v' : StageWidth U) (l : ℕ) (dim : U.n = l+1)
      (back : Space (J.n+J.k) → Space (U.n+U.k)) (power : ℕ),
      let Q := C.extend S
      C.retention = p ∧ C.clock = t ∧ C.changes.length = B.changes.length ∧ 0 < C.shape.length ∧
      (∀ q ∈ C.changes, q.Structural) ∧ (∀ a < J.n-X.n, ∀ sh ∈ C.shape, sh.keeps (.ordinary a) (.ordinary a)) ∧
      g.LiteralStart s ∧ g.sameInsertion C.retention ∧ S.shape = [] ∧ S.QuietPrelude 0 S.changes.length ∧
      (∀ q ∈ S.changes, q.Structural) ∧
      J.n = U.n ∧ U.b = 0 ∧ Q.Hits ∧ J.AnchorsKept U Q.earlier ∧
      HEq v'.exponent w.exponent ∧ (∃ j : Fin (U.d+1), v'.unit = .base j) ∧ v'.Regular U ∧
      EqOn (v'.current U) (w.current J ∘ Q.atStart) U.field.core.realDomain ∧
      (∀ x ∈ U.field.core.realDomain, ∀ nz : ¬ (X.slots i).core.tree.array.IsZero,
        X.history.value (X.division i nz) (Q.input x) = x (Fin.castAdd U.k (Fin.cast dim.symm (Fin.last l)))) ∧
      (∀ M, ∀ᶠ a in atTop, |U.anchors.point a (Fin.castAdd U.k (Fin.cast dim.symm (Fin.last l)))| ≤
        Q.hitScale (w.current J ∘ J.anchors.point) a ^ M) ∧
      (∀ x ∈ U.field.core.realDomain, back (Q.atStart x) = x) ∧
      (∃ A : ℝ, 0 < A ∧ ∀ᶠ a in atTop, DifferentiableAt ℝ back (J.anchors.point a) ∧
        ‖fderiv ℝ back (J.anchors.point a)‖ ≤ A) ∧
      1 ≤ power ∧ RoomIn U.anchors.point (Q.hitScale (w.current J ∘ J.anchors.point)) power
        (frozenSlice Q.oldFree U.anchors.point) U.field.core.realDomain ∧ Q.chargesAtHits (w.current J ∘ J.anchors.point) := by
  obtain ⟨⟨block,dimW,active,struct,nz,hs,visible,literal,old,oldRead,oldBound⟩,stored,stores⟩ := prepared
  obtain ⟨plain,noAdjust,regular,l,dim,_,base,normal,tiny⟩ := block
  let ρ := w.current J ∘ J.anchors.point
  have unit : ∀ᶠ a in atTop, 0 < ρ a ∧ ρ a ≤ 1 := by
    filter_upwards [reg.vanishes.1,reg.vanishes.2.eventually (gt_mem_nhds zero_lt_one)] with a ha hb
    exact ⟨ha,hb.le⟩
  obtain ⟨K,C,g,s,u,hu,O,V,cut,keep,H,power,ret,time,length,structC,activeC,keepC,literals,gs,ins,hret,hclock,hitsH,mapH,stepsH,hitsQ,mapQ,keptQ,hpower,roomQ⟩ :=
    fixed_regular_matched_cut_of_receipt B plain regular.1 dimW active struct p t v start hv clock ρ pw unit reg.vanishes.2 room receipt
  let U₀ := (K.selectedCut hu cut keep).endpoint
  let Q₀ := C.extend H.suffix
  have ins' : g.sameInsertion C.retention := by rw [ret]; exact ins
  have pass := gs.starts.passive_block
  obtain ⟨back,v₀,backRead,backJet,exponent,regV,paidV,widthV⟩ := B.matched_regular_width plain stored C g pass ins' dimW keepC
    u hu O V cut keep H hret hitsH mapH stepsH mapQ keptQ v hv (time.trans clock) old oldRead oldBound calculus w reg paid
  let g' := g.readingCut hu cut keep
  have pMap : H.input = g'.project (𝕜 := ℝ) := by
    change H.retention.project ∘ H.atStart = _
    rw [mapH,Function.comp_id,hret]
    rfl
  have admit : MapsTo g'.project U₀.field.core.realDomain W.field.core.realDomain := pMap ▸ hitsH.inside
  obtain ⟨l',dim',zero,normalQ,tinyQ⟩ := B.matched_last_coordinate plain regular.1 Q₀ hitsQ g' pass.readingCut
    (fun x hx => by rw [← pMap]; exact mapQ x hx) admit i nz l dim base normal v (time.trans clock) ρ (small l dim)
  have structQ₀ : ∀ q ∈ Q₀.changes, q.Structural := by
    intro q hq
    rw [Segment.extend_changes] at hq
    rcases List.mem_append.mp hq with mem | mem
    · exact structC q mem
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
      change z ∈ H.changes at hz
      rw [stepsH] at hz
      have good : z.Structural := by rcases List.mem_cons.mp hz with rfl | hz; trivial; obtain rfl := List.mem_singleton.mp hz; trivial
      exact good.cast _ _
  have leadQ : Q₀.literalFactors = [-extendScaleCoefficient Q₀.retention.node (exponentCoordinates X.m (X.firstExponent i nz))] := by
    rw [Segment.literalFactors,Segment.extend_changes,List.flatMap_append,Change.flatMap_cast,List.flatMap_append]
    change C.literalFactors ++ (H.changes.flatMap Change.instructions).flatMap (Instruction.literalExponents J.m) = _
    rw [literals,literal,List.map_singleton,extendScaleCoefficient_neg',stepsH]
    rfl
  have cofinalLower : ∃ N : ℕ, ∀ᶠ a in atTop, ρ a ^ N ≤ X.leadingSize i nz (Q₀.clock a) := by
    change ∃ N : ℕ, ∀ᶠ a in atTop, ρ a ^ N ≤ X.leadingSize i nz (C.clock a)
    rw [time]
    exact lower nz
  have chargesQ := Q₀.leading_normalization_charges hitsQ i nz structQ₀ leadQ ρ unit cofinalLower
  have freePos (j : Fin X.k) : Q₀.oldFree j = H.oldFree (B.oldFree j) := by
    have rel : H.retention.sameInsertion C.retention := by rw [hret]; exact ins'
    exact (B.replay_positions C H plain rel).2 j
  have slices : frozenSlice Q₀.oldFree U₀.anchors.point = frozenSlice H.retention.free U₀.anchors.point := by
    funext a
    ext x
    constructor
    · intro hx j
      obtain ⟨i,hi⟩ : ∃ i, B.oldFree i = j := by
        rw [show B.oldFree = Fin.cast B.sameFree from funext plain.oldFree]
        exact (finCongr B.sameFree).surjective j
      have e : Q₀.oldFree i = H.retention.free j := by
        rw [freePos,hi]
        apply Fin.ext
        rfl
      rw [← e]
      exact hx i
    · intro hx j
      have e : Q₀.oldFree j = H.retention.free (B.oldFree j) := by
        rw [freePos]
        apply Fin.ext
        rfl
      rw [e]
      exact hx (B.oldFree j)
  have room₀ : RoomIn U₀.anchors.point (Q₀.hitScale ρ) power (frozenSlice Q₀.oldFree U₀.anchors.point) U₀.field.core.realDomain := by
    rw [slices]
    exact roomQ
  obtain ⟨Y,A,H',P,v',plainP,hitsP,mapP,⟨O',V',stepsP⟩,exp',named,reg',width',chargesP,roomP⟩ :=
    Endpoint.store_width_with_exact_reading Q₀.earlier keptQ calculus w v₀ regV paidV widthV
  let U := H'.endpoint
  let S := H.suffix.extend P
  let Q := Q₀.extend P
  have assoc : Q = C.extend S := Segment.extend_assoc C H.suffix P
  have listS : S.changes = [.select,.narrow O V,.store v₀.unit,.select,.narrow O' V'] := by
    rw [Segment.extend_changes,show H.suffix.changes = H.changes from rfl,stepsH,stepsP]
    rfl
  have quiet : S.shape = [] := by rw [Segment.shape,listS]; rfl
  have quietPrelude : S.QuietPrelude 0 S.changes.length := by
    refine ⟨Nat.zero_le _,le_rfl,?_⟩
    rw [List.drop_zero,Nat.sub_zero,List.take_length,listS]
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl,by intro h; cases h⟩
  have structuralS : ∀ q ∈ S.changes, q.Structural := by
    rw [listS]
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> trivial
  have card : X.n ≤ J.n := by simpa using Fintype.card_le_of_injective p.ordinary p.ordinary.injective
  have card' : W.n ≤ K.n := by simpa using Fintype.card_le_of_injective g.ordinary g.ordinary.injective
  have dimU : J.n = U.n := by
    change J.n = K.n
    have := ins.2.2.2
    omega
  have normalU (x : Space (U.n+U.k)) (hx : x ∈ U.field.core.realDomain) (nz' : ¬ (X.slots i).core.tree.array.IsZero) :
      X.history.value (X.division i nz') (Q.input x) = x (Fin.castAdd U.k (Fin.cast dim'.symm (Fin.last l'))) := by
    rw [Segment.extend_input,mapP,Function.comp_id]
    have inside : P.atStart x ∈ U₀.field.core.realDomain := P.earlier.inside x hx
    rw [mapP,id_eq] at inside
    exact normalQ x inside
  have backU (x : Space (U.n+U.k)) (hx : x ∈ U.field.core.realDomain) : back (Q.atStart x) = x := by
    rw [Segment.extend_atStart,mapP,Function.comp_id]
    have inside : P.atStart x ∈ U₀.field.core.realDomain := P.earlier.inside x hx
    rw [mapP,id_eq] at inside
    exact backRead x inside
  have tinyU (M : ℕ) : ∀ᶠ a in atTop, |U.anchors.point a (Fin.castAdd U.k (Fin.cast dim'.symm (Fin.last l')))| ≤ Q.hitScale ρ a ^ M := by
    filter_upwards [hitsP.strict.tendsto_atTop.eventually (tinyQ M)] with a ha
    have e := hitsP.exact_hit a
    rw [plainP.input,mapP,id_eq] at e
    rw [e,Segment.extend_hitScale,← plainP.index]
    exact ha
  have roomU : RoomIn U.anchors.point (Q.hitScale ρ) power (frozenSlice Q.oldFree U.anchors.point) U.field.core.realDomain := by
    rw [Segment.extend_hitScale,← plainP.index]
    have nonnegUnit : ∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1 := unit.mono fun _ h => ⟨h.1.le,h.2⟩
    have unit₀ : ∀ᶠ a in atTop, 0 ≤ Q₀.hitScale ρ a ∧ Q₀.hitScale ρ a ≤ 1 :=
      (Endpoint.indexAt_strictMono Q₀.earlier).tendsto_atTop.eventually nonnegUnit
    exact roomP Q₀.oldFree (Q₀.hitScale ρ) power unit₀ room₀
  have chargesU := Q₀.charges_extend_at_hits P ρ (plainP.anchorsKept_of_hits hitsP) chargesQ chargesP
  refine ⟨K,U,C,S,g,s,v',l',dim',back,power,ret,time,length,activeC,structC,keepC,gs,ins',quiet,quietPrelude,structuralS,dimU,zero,?_⟩
  rw [← assoc]
  exact ⟨hitsQ.extend hitsP plainP,keptQ.trans (plainP.anchorsKept_of_hits hitsP), (heq_of_eq exp').trans exponent,
    ⟨Fin.last (U₀.d+1),named⟩,reg',width',normalU,tinyU,backU,backJet,hpower,roomU,chargesU⟩

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Fixed-start continuation implies the selected receipt used by
the common prefix construction. -/
theorem matched_thickness_prefix (replay : FixedRegularContinuation source)
    (calculus : Packages.FormulaPacketClosure source)
    (B : Segment X X W) (L : Layout B 0 0) (i : Fin (X.d+1)) (δ : NumericalWidth)
    (prepared : PreparedThicknessReadings i δ B L)
    (p : Retention X J) (t v : ℕ → ℕ) (start : p.LiteralStart t) (hv : StrictMono v) (clock : t = B.index ∘ v)
    (w : StageWidth J) (reg : w.Regular J) (paid : w.moderateUnit J)
    (lower : ∀ nz : ¬ (X.slots i).core.tree.array.IsZero, ∃ N : ℕ,
      ∀ᶠ a in atTop, w.current J (J.anchors.point a) ^ N ≤ X.leadingSize i nz (t a))
    (small : ∀ (l : ℕ) (dim : W.n = l+1) (M : ℕ), ∀ᶠ a in atTop,
      |W.anchors.point (v a) (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l)))| ≤ w.current J (J.anchors.point a) ^ M)
    (pw : ℕ) (room : RoomIn J.anchors.point (w.current J ∘ J.anchors.point) pw
      (frozenSlice p.free J.anchors.point) J.field.core.realDomain) :
    ∃ (K U : Endpoint source) (C : Segment X J K) (S : Segment K K U)
      (g : Retention W K) (s : ℕ → ℕ) (v' : StageWidth U) (l : ℕ) (dim : U.n = l+1)
      (back : Space (J.n+J.k) → Space (U.n+U.k)) (power : ℕ),
      let Q := C.extend S
      C.retention = p ∧ C.clock = t ∧ C.changes.length = B.changes.length ∧ 0 < C.shape.length ∧
      (∀ q ∈ C.changes, q.Structural) ∧ (∀ a < J.n-X.n, ∀ sh ∈ C.shape, sh.keeps (.ordinary a) (.ordinary a)) ∧
      g.LiteralStart s ∧ g.sameInsertion C.retention ∧ S.shape = [] ∧ S.QuietPrelude 0 S.changes.length ∧
      (∀ q ∈ S.changes, q.Structural) ∧
      J.n = U.n ∧ U.b = 0 ∧ Q.Hits ∧ J.AnchorsKept U Q.earlier ∧
      HEq v'.exponent w.exponent ∧ (∃ j : Fin (U.d+1), v'.unit = .base j) ∧ v'.Regular U ∧
      EqOn (v'.current U) (w.current J ∘ Q.atStart) U.field.core.realDomain ∧
      (∀ x ∈ U.field.core.realDomain, ∀ nz : ¬ (X.slots i).core.tree.array.IsZero,
        X.history.value (X.division i nz) (Q.input x) = x (Fin.castAdd U.k (Fin.cast dim.symm (Fin.last l)))) ∧
      (∀ M, ∀ᶠ a in atTop, |U.anchors.point a (Fin.castAdd U.k (Fin.cast dim.symm (Fin.last l)))| ≤
        Q.hitScale (w.current J ∘ J.anchors.point) a ^ M) ∧
      (∀ x ∈ U.field.core.realDomain, back (Q.atStart x) = x) ∧
      (∃ A : ℝ, 0 < A ∧ ∀ᶠ a in atTop, DifferentiableAt ℝ back (J.anchors.point a) ∧
        ‖fderiv ℝ back (J.anchors.point a)‖ ≤ A) ∧
      1 ≤ power ∧ RoomIn U.anchors.point (Q.hitScale (w.current J ∘ J.anchors.point)) power
        (frozenSlice Q.oldFree U.anchors.point) U.field.core.realDomain ∧ Q.chargesAtHits (w.current J ∘ J.anchors.point) := by
  have unit : ∀ᶠ a in atTop, 0 < (w.current J ∘ J.anchors.point) a ∧ (w.current J ∘ J.anchors.point) a ≤ 1 := by
    filter_upwards [reg.vanishes.1,reg.vanishes.2.eventually (gt_mem_nhds zero_lt_one)] with a ha hb
    exact ⟨ha,hb.le⟩
  have data := prepared.1
  have block := data.1
  obtain ⟨plain,_,regular,_,_,_,_,_,_⟩ := block
  have receipt := replay X W J B plain regular.1 data.2.1 data.2.2.1 data.2.2.2.1 p t v start.starts hv clock
    (w.current J ∘ J.anchors.point) pw unit reg.vanishes.2 room
  exact matched_thickness_prefix_of_receipt calculus B L i δ prepared p t v start hv clock w reg paid lower small pw room receipt

#print axioms matched_thickness_prefix_of_receipt
#print axioms Retention.Starts.passive_block
#print axioms matched_thickness_prefix

end InductionCases
end Hilbert16.CleanRoom
