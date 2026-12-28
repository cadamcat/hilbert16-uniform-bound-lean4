import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CoarseIdentity
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Division
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InsertionIndex
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionRoom
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompletedPrefixReplay
import Hilbert16.CleanRoom.Tools.CompletedReplayHits
import Hilbert16.CleanRoom.Tools.DirectChainSensitivity
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.DirectPromotionUnit
import Hilbert16.CleanRoom.Tools.MatchedCutWidth
import Hilbert16.CleanRoom.Tools.MatchedSignedChart
import Hilbert16.CleanRoom.Tools.PrefixPrimitive
import Hilbert16.CleanRoom.Tools.PrimitiveRowModels
import Hilbert16.CleanRoom.Tools.PromoteLastMatched
import Hilbert16.CleanRoom.Tools.PromotionLiftAssembly
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionReplayFields
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.UnboundedAxisRead
import Hilbert16.CleanRoom.WidthScale
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FlagSequences.ExponentTransport
/-! # The completed signed promotion and its original scalar

On the selected retest of the regular ordinary block, the signed
width is read on a common product room and solved at the actual
hits. The room for the original scalar follows by shrinking its
radius to the original leading monomial times the width.
Source: `05-elimination.tex:100–117,627–635,687–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/-- Decreasing the nonnegative radius base preserves a power room. -/
theorem RoomIn.smaller_base {N : ℕ} {a : ℕ → Space N} {ρ σ : ℕ → ℝ} {pw : ℕ}
    {slice : ℕ → Set (Space N)} {U : Set (Space N)} (room : RoomIn a ρ pw slice U)
    (bounds : ∀ᶠ i in atTop, 0 ≤ σ i ∧ σ i ≤ ρ i) : RoomIn a σ pw slice U := by
  obtain ⟨c,hc,room⟩ := room
  refine ⟨c,hc,?_⟩
  filter_upwards [room,bounds] with i hi hb x hx
  apply hi
  exact ⟨Metric.mem_ball.mpr ((Metric.mem_ball.mp hx.1).trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.1 hb.2 _) hc.le)),hx.2⟩

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X W : Endpoint source}

namespace Segment

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected signed width and its actual retested reference room
produce a full-dimensional exact member with an output unit and
power room at the size of the original distinguished scalar. -/
theorem matched_promotion_block_with_factors_and_rows (calculus : Packages.FormulaPacketClosure source)
    (B : Segment X X W) (plain : B.Plain) (hits : B.Hits)
    (structural : ∀ c ∈ B.changes, c.Structural) (active : 0 < B.shape.length)
    (i : Fin (X.d+1)) (nz : ¬ (X.slots i).core.tree.array.IsZero)
    (l : ℕ) (dim : W.n = l+1) (same : W.n = X.n) (base : W.b = 0)
    (read : ∀ x ∈ W.field.core.realDomain, X.history.value (X.division i nz) (B.input x) =
      x (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l))))
    (R : FloorPlan W) (one : R.OneResidual) (sign : Bool)
    (signed : ∀ a, R.value a * lateralSign sign =
      W.anchors.point (R.extension.subsequence a) (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l))))
    (room : R.initialRoom) :
    ∃ (J K E : Endpoint source) (C : Segment X J K) (S : Segment K K E)
      (p : Retention W K) (w : StageWidth K) (l' : ℕ) (dim' : K.n = l'+1)
      (c : Space l') (q : Promotion l' K.m K.k) (pw : ℕ),
      let Q := C.extend S
      let ρ := fun a => min 1 |X.samples i (Q.clock a)|
      ∃ (hQ : Q.Hits), C.retention.PrimitiveRowModels ∧ C.Hits ∧ S.Plain ∧ S.Hits ∧
        (∀ v ∈ C.changes, v.Structural) ∧ 0 < C.shape.length ∧
        p.sameInsertion C.retention ∧ p.Passive ∧ K.n+K.k = W.n+W.k+1 ∧
        C.literalFactors = B.literalFactors.map (Hilbert16.FlagSequences.extendScaleCoefficient C.retention.node) ∧
        (∀ a < J.n-X.n, ∀ sh ∈ C.shape, sh.keeps (.ordinary a) (.ordinary a)) ∧
        S.changes = [.promotion (K.d+1) c q none] ∧
        Fin.cast (by rw [dim']) q.directSlot ∉ range p.position ∧
        E.n = l' ∧ E.n+E.k = X.n+X.k ∧ w.Regular K ∧ w.logRemainder K ∧
        q.sign = sign ∧ q.exponent = w.exponent ∧
        (∃ v : ℕ → ℕ, StrictMono v ∧ ∀ a, p.project (K.anchors.point a) = W.anchors.point (v a)) ∧
        (∀ x ∈ K.field.core.realDomain, C.input x = B.input (p.project x)) ∧
        (∀ x ∈ E.field.core.realDomain, S.input x (Fin.castAdd K.k (Fin.cast dim'.symm (Fin.last l'))) =
          w.current K (S.input x) * lateralSign sign) ∧
        (∀ x ∈ E.field.core.realDomain, X.history.value (X.division i nz) (Q.input x) =
          w.current K (S.input x) * lateralSign sign) ∧
        MapsTo p.project K.field.core.realDomain W.field.core.realDomain ∧
        (R.ChainSensitivity → ∀ᶠ a in atTop,
          w.current K (S.input (E.anchors.point a)) / 2 ≤
            |fderiv ℝ (w.current K) (S.input (E.anchors.point a)) (Pi.single (Fin.cast (by rw [dim']) q.directSlot) 1)|) ∧
        (∀ᶠ a in atTop, Q.hitScale ρ a ≤ w.current K (S.input (E.anchors.point a))) ∧
        E.UnitAt (Q.outputSlot i hQ.slots) ∧ 1 ≤ pw ∧
        Tendsto (Q.hitScale ρ) atTop (𝓝 0) ∧
        (∀ᶠ a in atTop, 0 < Q.hitScale ρ a ∧ Q.hitScale ρ a ≤ 1) ∧
        RoomIn E.anchors.point (Q.hitScale ρ) pw (frozenSlice Q.oldFree E.anchors.point)
          E.field.core.realDomain := by
  obtain ⟨K,p,s,l',dim',w,pw,rows,chron,primitive,oneK,zero,regular,log,signedK,hpw,roomK,lowerK⟩ :=
    R.matched_signed_chart_with_sensitivity_and_rows one l dim base sign signed room
  obtain ⟨J,C,ins,structC,valid,activeC,keepC,clock,map,replayFactors,start,_⟩ :=
    B.replay_completed_prefix_with_alignment plain structural active p s chron primitive
  obtain ⟨t,ht,U,V,cut,keep,H,hp,hs,hitsH,inputH,indexH,changesH,hitsC0,mapC0,room0⟩ :=
    B.completed_replay_hits_with_cut plain hits C p s chron primitive ins start.count clock map
  let K₀ := (K.selectedCut ht cut keep).endpoint
  let C₀ := C.extend H.suffix
  let p₀ := p.readingCut ht cut keep
  let w₀ : StageWidth K₀ := w
  have pass : p₀.Passive := chron.2.1.readingCut
  have dim₀ : K₀.n = l'+1 := dim'
  have zero₀ : K₀.b (Fin.cast dim₀.symm (Fin.last l')) = 0 := zero
  have one₀ : K₀.n+K₀.k = W.n+W.k+1 := oneK
  obtain ⟨reg₀,log₀,values₀⟩ := w.current_readingCut (ht := ht) (cut := cut) (keep := keep) log
  have anchor₀ (a : ℕ) : K₀.anchors.point a = K.anchors.point (t a) := rfl
  have hit₀ : ∀ᶠ a in atTop, K₀.anchors.point a (Fin.castAdd K₀.k (Fin.cast dim₀.symm (Fin.last l'))) =
      w₀.current K₀ (K₀.anchors.point a) * lateralSign sign := by
    filter_upwards [ht.tendsto_atTop.eventually signedK] with a ha
    have eq := values₀ _ (K₀.anchors.admissible a)
    change w₀.current K₀ (K₀.anchors.point a) = w.current K (K₀.anchors.point a) at eq
    rw [eq,anchor₀]
    exact ha
  let ν := w.current K ∘ K.anchors.point
  let ν₀ := w₀.current K₀ ∘ K₀.anchors.point
  have unitK : ∀ᶠ a in atTop, 0 ≤ ν a ∧ ν a ≤ 1 := by
    obtain ⟨pos,lim⟩ := regular.vanishes
    filter_upwards [pos,lim.eventually (gt_mem_nhds zero_lt_one)] with a ha hb
    exact ⟨ha.le,hb.le⟩
  have eqν : ν₀ = ν ∘ t := by
    funext a
    change w₀.current K₀ (K₀.anchors.point a) = w.current K (K.anchors.point (t a))
    exact (values₀ _ (K₀.anchors.admissible a)).trans (congrArg (w.current K) (anchor₀ a))
  have room₀ : RoomIn K₀.anchors.point ν₀ pw (frozenSlice p₀.free K₀.anchors.point) K₀.field.core.realDomain := by
    rw [eqν]
    have take := room0 unitK roomK
    rw [hp] at take
    exact take
  have posW : 0 < W.n := by omega
  obtain ⟨E,S,c,q,plainS,hitsS,nE,signQ,expQ,steps,residual,equation,roomS⟩ :=
    Endpoint.promote_last_with_log (W := W) (K := K₀) calculus l' dim₀ p₀ pass posW one₀ zero₀ w₀ log₀ sign hit₀
  let Q := C₀.extend S
  have hQ : Q.Hits := hitsC0.extend hitsS plainS
  have projectH : H.input = p₀.project := by
    change H.retention.project ∘ H.atStart = p₀.project
    rw [inputH,hp,Function.comp_id]
    rfl
  have last : p₀.ordinary (Fin.cast dim.symm (Fin.last l)) = Fin.cast dim₀.symm (Fin.last l') :=
    pass.last_coordinate l l' dim dim₀
  have normalized (x : Space (E.n+E.k)) (hx : x ∈ E.field.core.realDomain) :
      X.history.value (X.division i nz) (Q.input x) = w₀.current K₀ (S.input x) * lateralSign sign := by
    have inside := hitsS.inside hx
    have hh := hitsH.inside inside
    rw [projectH] at hh
    rw [Segment.extend_input,Function.comp_apply,← plainS.input,mapC0 _ inside,projectH,read _ hh,
      Retention.project,Fin.append_left,last]
    exact equation x hx
  have outUnit := Q.unit_of_direct_promotion hQ S plainS hitsS calculus i nz w₀ reg₀ sign normalized
  have dimE : E.n+E.k = X.n+X.k := by
    have freeE := S.sameFree
    have freeW := B.sameFree
    omega
  have freePos (j : Fin X.k) : Q.oldFree j = Fin.cast S.sameFree (p₀.free (B.oldFree j)) := by
    have relation : H.retention.sameInsertion C.retention := by rw [hp]; exact ins
    have r := (B.replay_positions C H plain relation).2 j
    apply Fin.ext
    have e : (C₀.oldFree j).val = (H.oldFree (B.oldFree j)).val := congrArg Fin.val r
    have f : (H.oldFree (B.oldFree j)).val = (p₀.free (B.oldFree j)).val := by
      simp only [Segment.oldFree,Fin.val_cast,hp]
      try rfl
    exact e.trans f
  have slices : frozenSlice Q.oldFree E.anchors.point =
      frozenSlice (fun j => Fin.cast S.sameFree (p₀.free j)) E.anchors.point := by
    funext a
    ext x
    constructor
    · intro hx j
      obtain ⟨v,hv⟩ : ∃ v, B.oldFree v = j := by
        rw [show B.oldFree = Fin.cast B.sameFree from funext plain.oldFree]
        exact (finCongr B.sameFree).surjective j
      change x (Fin.natAdd E.n (Fin.cast S.sameFree (p₀.free j))) =
        E.anchors.point a (Fin.natAdd E.n (Fin.cast S.sameFree (p₀.free j)))
      rw [← hv,← freePos]
      exact hx v
    · intro hx j
      rw [freePos]
      exact hx (B.oldFree j)
  obtain ⟨pos₀,lim₀⟩ := reg₀.vanishes
  have hν₀ : ∀ᶠ a in atTop, 0 ≤ ν₀ a ∧ ν₀ a ≤ 1 := by
    filter_upwards [pos₀,lim₀.eventually (gt_mem_nhds zero_lt_one)] with a ha hb
    exact ⟨ha.le,hb.le⟩
  have roomE := roomS p₀.free ν₀ pw hν₀ room₀
  rw [← slices] at roomE
  let ρ := fun a => min 1 |X.samples i (Q.clock a)|
  have fact (a : ℕ) : X.samples i (Q.index a) =
      X.leadingSize i nz (Q.index a) * ((ν₀ ∘ S.index) a * lateralSign sign) := by
    have eq := normalized (E.anchors.point a) (E.anchors.admissible a)
    rw [hQ.exact_hit,hitsS.exact_hit,X.division_value] at eq
    have no : X.leadingSize i nz (Q.index a) ≠ 0 := Real.exp_ne_zero _
    exact ((div_eq_iff no).mp eq).trans (mul_comm _ _)
  have absSign : |lateralSign sign| = 1 := by cases sign <;> simp [lateralSign]
  have unit : ∀ᶠ a in atTop, 0 < Q.hitScale ρ a ∧ Q.hitScale ρ a ≤ (ν₀ ∘ S.index) a := by
    filter_upwards [hQ.strict.tendsto_atTop.eventually (monomial_eventually_le X.field X.anchors (X.first_nonnegative i nz)),
      hitsS.strict.tendsto_atTop.eventually pos₀] with a small positive
    change min 1 |X.samples i (Q.index a)| > 0 ∧ min 1 |X.samples i (Q.index a)| ≤ _
    change 0 < (ν₀ ∘ S.index) a at positive
    rw [fact,abs_mul,abs_mul,absSign,mul_one,abs_of_pos positive]
    have leading : 0 < X.leadingSize i nz (Q.index a) := Real.exp_pos _
    exact ⟨lt_min one_pos (mul_pos (abs_pos.mpr leading.ne') positive),
      (min_le_right _ _).trans (mul_le_of_le_one_left positive.le small)⟩
  have lim : Tendsto (Q.hitScale ρ) atTop (𝓝 0) := by
    apply squeeze_zero' (unit.mono fun _ h => h.1.le) (unit.mono fun _ h => h.2)
    exact lim₀.comp hitsS.strict.tendsto_atTop
  have roomQ := roomE.smaller_base (unit.mono fun _ h => ⟨h.1.le,h.2⟩)
  have struct₀ : ∀ v ∈ C₀.changes, v.Structural := by
    rw [Segment.extend_changes]
    intro v hv
    rcases List.mem_append.mp hv with h | h
    · exact structC v h
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      change u ∈ H.changes at hu
      rw [changesH] at hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact Change.Structural.cast _ _ trivial
      · obtain rfl := List.mem_singleton.mp hu
        exact Change.Structural.cast _ _ trivial
  have shapes₀ : C₀.shape = C.shape := by
    rw [Segment.shape,Segment.extend_changes,List.filterMap_append]
    change C.shape ++ (H.changes.map (Change.cast C.sameFlag.symm C.sameFree.symm)).filterMap Change.shape = C.shape
    rw [changesH]
    have noShapes {a b a' b' d : ℕ} (hm : a = a') (hk : b = b') (O : Set (Space d)) (V : Set (Space b)) :
        (([.select,.narrow O V] : List (Change a b)).map (Change.cast hm hk)).filterMap Change.shape = [] := by
      subst a'
      subst b'
      rfl
    have empty := noShapes C.sameFlag.symm C.sameFree.symm U V
    rw [empty,List.append_nil]
  have primitiveModels : C₀.retention.PrimitiveRowModels :=
    rows.of_same_start ins C.earlier.first_eq B.sameFlag
  refine ⟨J,K₀,E,C₀,S,p₀,w₀,l',dim₀,c,q,pw,hQ,primitiveModels,hitsC0,plainS,hitsS,struct₀,shapes₀ ▸ activeC,?_,pass,
    one₀,?_,?_,steps,residual,nE,dimE,reg₀,log₀,signQ,expQ,?_,?_,equation,normalized,?_,?_,?_,outUnit,hpw,lim,?_,roomQ⟩
  · exact ins
  · have factors₀ : C₀.literalFactors = C.literalFactors := by
      rw [Segment.literalFactors,Segment.extend_changes,List.flatMap_append,Change.flatMap_cast,List.flatMap_append]
      change C.literalFactors ++ (H.changes.flatMap Change.instructions).flatMap (Instruction.literalExponents J.m) = C.literalFactors
      rw [changesH]
      simp [Change.instructions,Instruction.literalExponents]
    exact factors₀.trans replayFactors
  · rw [shapes₀]
    exact keepC
  · refine ⟨H.index,hitsH.strict,fun a => ?_⟩
    rw [← projectH]
    exact hitsH.exact_hit a
  · intro x hx
    rw [← projectH]
    exact mapC0 x hx
  · intro x hx
    rw [← projectH]
    exact hitsH.inside hx
  · intro sensitivity
    let ξ : Fin (K.n+K.k) := Fin.cast (by rw [dim']; rfl) q.directSlot
    have outside : ξ ∉ range p.position := residual
    filter_upwards [(ht.comp hitsS.strict).tendsto_atTop.eventually (lowerK sensitivity ξ outside)] with a ha
    let z := K₀.anchors.point (S.index a)
    have inRoom := K₀.anchors.admissible (S.index a)
    have eqFun : w₀.current K₀ =ᶠ[𝓝 z] w.current K := by
      filter_upwards [K₀.field.core.realDomain_open.mem_nhds inRoom] with x hx
      exact values₀ x hx
    have read := values₀ z inRoom
    change w₀.current K₀ z = w.current K z at read
    rw [hitsS.exact_hit]
    change w₀.current K₀ z / 2 ≤ |fderiv ℝ (w₀.current K₀) z (Pi.single ξ 1)|
    rw [read,eqFun.fderiv_eq]
    exact ha
  · filter_upwards [unit] with a ha
    rw [hitsS.exact_hit]
    exact ha.2
  · filter_upwards [unit] with a ha
    exact ⟨ha.1,min_le_left _ _⟩

theorem matched_promotion_block_with_factors (calculus : Packages.FormulaPacketClosure source)
    (B : Segment X X W) (plain : B.Plain) (hits : B.Hits)
    (structural : ∀ c ∈ B.changes, c.Structural) (active : 0 < B.shape.length)
    (i : Fin (X.d+1)) (nz : ¬ (X.slots i).core.tree.array.IsZero)
    (l : ℕ) (dim : W.n = l+1) (same : W.n = X.n) (base : W.b = 0)
    (read : ∀ x ∈ W.field.core.realDomain, X.history.value (X.division i nz) (B.input x) =
      x (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l))))
    (R : FloorPlan W) (one : R.OneResidual) (sign : Bool)
    (signed : ∀ a, R.value a * lateralSign sign =
      W.anchors.point (R.extension.subsequence a) (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l))))
    (room : R.initialRoom) :
    ∃ (J K E : Endpoint source) (C : Segment X J K) (S : Segment K K E)
      (p : Retention W K) (w : StageWidth K) (l' : ℕ) (dim' : K.n = l'+1)
      (c : Space l') (q : Promotion l' K.m K.k) (pw : ℕ),
      let Q := C.extend S
      let ρ := fun a => min 1 |X.samples i (Q.clock a)|
      ∃ (hQ : Q.Hits), C.Hits ∧ S.Plain ∧ S.Hits ∧
        (∀ v ∈ C.changes, v.Structural) ∧ 0 < C.shape.length ∧
        p.sameInsertion C.retention ∧ p.Passive ∧ K.n+K.k = W.n+W.k+1 ∧
        C.literalFactors = B.literalFactors.map (Hilbert16.FlagSequences.extendScaleCoefficient C.retention.node) ∧
        (∀ a < J.n-X.n, ∀ sh ∈ C.shape, sh.keeps (.ordinary a) (.ordinary a)) ∧
        S.changes = [.promotion (K.d+1) c q none] ∧
        Fin.cast (by rw [dim']) q.directSlot ∉ range p.position ∧
        E.n = l' ∧ E.n+E.k = X.n+X.k ∧ w.Regular K ∧ w.logRemainder K ∧
        q.sign = sign ∧ q.exponent = w.exponent ∧
        (∃ v : ℕ → ℕ, StrictMono v ∧ ∀ a, p.project (K.anchors.point a) = W.anchors.point (v a)) ∧
        (∀ x ∈ K.field.core.realDomain, C.input x = B.input (p.project x)) ∧
        (∀ x ∈ E.field.core.realDomain, S.input x (Fin.castAdd K.k (Fin.cast dim'.symm (Fin.last l'))) =
          w.current K (S.input x) * lateralSign sign) ∧
        (∀ x ∈ E.field.core.realDomain, X.history.value (X.division i nz) (Q.input x) =
          w.current K (S.input x) * lateralSign sign) ∧
        MapsTo p.project K.field.core.realDomain W.field.core.realDomain ∧
        (R.ChainSensitivity → ∀ᶠ a in atTop,
          w.current K (S.input (E.anchors.point a)) / 2 ≤
            |fderiv ℝ (w.current K) (S.input (E.anchors.point a)) (Pi.single (Fin.cast (by rw [dim']) q.directSlot) 1)|) ∧
        (∀ᶠ a in atTop, Q.hitScale ρ a ≤ w.current K (S.input (E.anchors.point a))) ∧
        E.UnitAt (Q.outputSlot i hQ.slots) ∧ 1 ≤ pw ∧
        Tendsto (Q.hitScale ρ) atTop (𝓝 0) ∧
        (∀ᶠ a in atTop, 0 < Q.hitScale ρ a ∧ Q.hitScale ρ a ≤ 1) ∧
        RoomIn E.anchors.point (Q.hitScale ρ) pw (frozenSlice Q.oldFree E.anchors.point)
          E.field.core.realDomain := by
  obtain ⟨J,K,E,C,S,p,w,l',dim',c,q,pw,hQ,_,rest⟩ :=
    Segment.matched_promotion_block_with_factors_and_rows calculus B plain hits structural active
      i nz l dim same base read R one sign signed room
  exact ⟨J,K,E,C,S,p,w,l',dim',c,q,pw,hQ,rest⟩

/-- The selected exact member with its reference derivative data. -/
theorem matched_promotion_block_with_reference (calculus : Packages.FormulaPacketClosure source)
    (B : Segment X X W) (plain : B.Plain) (hits : B.Hits)
    (structural : ∀ c ∈ B.changes, c.Structural) (active : 0 < B.shape.length)
    (i : Fin (X.d+1)) (nz : ¬ (X.slots i).core.tree.array.IsZero)
    (l : ℕ) (dim : W.n = l+1) (same : W.n = X.n) (base : W.b = 0)
    (read : ∀ x ∈ W.field.core.realDomain, X.history.value (X.division i nz) (B.input x) =
      x (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l))))
    (R : FloorPlan W) (one : R.OneResidual) (sign : Bool)
    (signed : ∀ a, R.value a * lateralSign sign =
      W.anchors.point (R.extension.subsequence a) (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l))))
    (room : R.initialRoom) :
    ∃ (J K E : Endpoint source) (C : Segment X J K) (S : Segment K K E)
      (p : Retention W K) (w : StageWidth K) (l' : ℕ) (dim' : K.n = l'+1)
      (c : Space l') (q : Promotion l' K.m K.k) (pw : ℕ),
      let Q := C.extend S
      let ρ := fun a => min 1 |X.samples i (Q.clock a)|
      ∃ (hQ : Q.Hits), C.Hits ∧ S.Plain ∧ S.Hits ∧
        (∀ v ∈ C.changes, v.Structural) ∧ 0 < C.shape.length ∧
        p.sameInsertion C.retention ∧ p.Passive ∧ K.n+K.k = W.n+W.k+1 ∧
        (∀ a < J.n-X.n, ∀ sh ∈ C.shape, sh.keeps (.ordinary a) (.ordinary a)) ∧
        S.changes = [.promotion (K.d+1) c q none] ∧
        Fin.cast (by rw [dim']) q.directSlot ∉ range p.position ∧
        E.n = l' ∧ E.n+E.k = X.n+X.k ∧ w.Regular K ∧ w.logRemainder K ∧
        q.sign = sign ∧ q.exponent = w.exponent ∧
        (∃ v : ℕ → ℕ, StrictMono v ∧ ∀ a, p.project (K.anchors.point a) = W.anchors.point (v a)) ∧
        (∀ x ∈ K.field.core.realDomain, C.input x = B.input (p.project x)) ∧
        (∀ x ∈ E.field.core.realDomain, S.input x (Fin.castAdd K.k (Fin.cast dim'.symm (Fin.last l'))) =
          w.current K (S.input x) * lateralSign sign) ∧
        (∀ x ∈ E.field.core.realDomain, X.history.value (X.division i nz) (Q.input x) =
          w.current K (S.input x) * lateralSign sign) ∧
        MapsTo p.project K.field.core.realDomain W.field.core.realDomain ∧
        (R.ChainSensitivity → ∀ᶠ a in atTop,
          w.current K (S.input (E.anchors.point a)) / 2 ≤
            |fderiv ℝ (w.current K) (S.input (E.anchors.point a)) (Pi.single (Fin.cast (by rw [dim']) q.directSlot) 1)|) ∧
        (∀ᶠ a in atTop, Q.hitScale ρ a ≤ w.current K (S.input (E.anchors.point a))) ∧
        E.UnitAt (Q.outputSlot i hQ.slots) ∧ 1 ≤ pw ∧
        Tendsto (Q.hitScale ρ) atTop (𝓝 0) ∧
        (∀ᶠ a in atTop, 0 < Q.hitScale ρ a ∧ Q.hitScale ρ a ≤ 1) ∧
        RoomIn E.anchors.point (Q.hitScale ρ) pw (frozenSlice Q.oldFree E.anchors.point)
          E.field.core.realDomain := by
  obtain ⟨J,K,E,C,S,p,w,l',dim',c,q,pw,hQ,hC,plainS,hS,structuralC,activeC,ins,pass,oneK,_,
    keep,steps,residual,nE,dimE,reg,log,signQ,expQ,clock,map,equation,normalized,admit,lower,small,outUnit,hpw,lim,positive,roomQ⟩ :=
    Segment.matched_promotion_block_with_factors calculus B plain hits structural active i nz l dim same base read R one sign signed room
  exact ⟨J,K,E,C,S,p,w,l',dim',c,q,pw,hQ,hC,plainS,hS,structuralC,activeC,ins,pass,oneK,
    keep,steps,residual,nE,dimE,reg,log,signQ,expQ,clock,map,equation,normalized,admit,lower,small,outUnit,hpw,lim,positive,roomQ⟩

#print axioms matched_promotion_block_with_factors_and_rows
#print axioms matched_promotion_block_with_factors

/-- The selected exact member also retains its coordinate maps. -/
theorem matched_promotion_block_with_maps (calculus : Packages.FormulaPacketClosure source)
    (B : Segment X X W) (plain : B.Plain) (hits : B.Hits)
    (structural : ∀ c ∈ B.changes, c.Structural) (active : 0 < B.shape.length)
    (i : Fin (X.d+1)) (nz : ¬ (X.slots i).core.tree.array.IsZero)
    (l : ℕ) (dim : W.n = l+1) (same : W.n = X.n) (base : W.b = 0)
    (read : ∀ x ∈ W.field.core.realDomain, X.history.value (X.division i nz) (B.input x) =
      x (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l))))
    (R : FloorPlan W) (one : R.OneResidual) (sign : Bool)
    (signed : ∀ a, R.value a * lateralSign sign =
      W.anchors.point (R.extension.subsequence a) (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l))))
    (room : R.initialRoom) :
    ∃ (J K E : Endpoint source) (C : Segment X J K) (S : Segment K K E)
      (p : Retention W K) (w : StageWidth K) (l' : ℕ) (dim' : K.n = l'+1)
      (c : Space l') (q : Promotion l' K.m K.k) (pw : ℕ),
      let Q := C.extend S
      let ρ := fun a => min 1 |X.samples i (Q.clock a)|
      ∃ (hQ : Q.Hits), C.Hits ∧ S.Plain ∧ S.Hits ∧
        (∀ v ∈ C.changes, v.Structural) ∧ 0 < C.shape.length ∧
        p.sameInsertion C.retention ∧ p.Passive ∧ K.n+K.k = W.n+W.k+1 ∧
        (∀ a < J.n-X.n, ∀ sh ∈ C.shape, sh.keeps (.ordinary a) (.ordinary a)) ∧
        S.changes = [.promotion (K.d+1) c q none] ∧
        Fin.cast (by rw [dim']) q.directSlot ∉ range p.position ∧
        E.n = l' ∧ E.n+E.k = X.n+X.k ∧ w.Regular K ∧ w.logRemainder K ∧
        q.sign = sign ∧ q.exponent = w.exponent ∧
        (∃ v : ℕ → ℕ, StrictMono v ∧ ∀ a, p.project (K.anchors.point a) = W.anchors.point (v a)) ∧
        (∀ x ∈ K.field.core.realDomain, C.input x = B.input (p.project x)) ∧
        (∀ x ∈ E.field.core.realDomain, S.input x (Fin.castAdd K.k (Fin.cast dim'.symm (Fin.last l'))) =
          w.current K (S.input x) * lateralSign sign) ∧
        (∀ x ∈ E.field.core.realDomain, X.history.value (X.division i nz) (Q.input x) =
          w.current K (S.input x) * lateralSign sign) ∧
        E.UnitAt (Q.outputSlot i hQ.slots) ∧ 1 ≤ pw ∧
        Tendsto (Q.hitScale ρ) atTop (𝓝 0) ∧
        (∀ᶠ a in atTop, 0 < Q.hitScale ρ a ∧ Q.hitScale ρ a ≤ 1) ∧
        RoomIn E.anchors.point (Q.hitScale ρ) pw (frozenSlice Q.oldFree E.anchors.point)
          E.field.core.realDomain := by
  obtain ⟨J,K,E,C,S,p,w,l',dim',c,q,pw,hQ,hC,plainS,hS,structuralC,activeC,ins,pass,oneK,
    keep,steps,residual,nE,dimE,reg,log,signQ,expQ,clock,map,equation,normalized,_,_,_,outUnit,hpw,lim,positive,roomQ⟩ :=
    Segment.matched_promotion_block_with_reference calculus B plain hits structural active i nz l dim same base read R one sign signed room
  exact ⟨J,K,E,C,S,p,w,l',dim',c,q,pw,hQ,hC,plainS,hS,structuralC,activeC,ins,pass,oneK,
    keep,steps,residual,nE,dimE,reg,log,signQ,expQ,clock,map,equation,normalized,outUnit,hpw,lim,positive,roomQ⟩

#print axioms matched_promotion_block_with_reference

/-- The selected exact member retains its original unit and power room. -/
theorem matched_promotion_block (calculus : Packages.FormulaPacketClosure source)
    (B : Segment X X W) (plain : B.Plain) (hits : B.Hits)
    (structural : ∀ c ∈ B.changes, c.Structural) (active : 0 < B.shape.length)
    (i : Fin (X.d+1)) (nz : ¬ (X.slots i).core.tree.array.IsZero)
    (l : ℕ) (dim : W.n = l+1) (same : W.n = X.n) (base : W.b = 0)
    (read : ∀ x ∈ W.field.core.realDomain, X.history.value (X.division i nz) (B.input x) =
      x (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l))))
    (R : FloorPlan W) (one : R.OneResidual) (sign : Bool)
    (signed : ∀ a, R.value a * lateralSign sign =
      W.anchors.point (R.extension.subsequence a) (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l))))
    (room : R.initialRoom) :
    ∃ (J K E : Endpoint source) (C : Segment X J K) (S : Segment K K E)
      (p : Retention W K) (w : StageWidth K) (l' : ℕ) (dim' : K.n = l'+1)
      (c : Space l') (q : Promotion l' K.m K.k) (pw : ℕ),
      let Q := C.extend S
      let ρ := fun a => min 1 |X.samples i (Q.clock a)|
      ∃ (hQ : Q.Hits), C.Hits ∧ S.Plain ∧ S.Hits ∧
        (∀ v ∈ C.changes, v.Structural) ∧ 0 < C.shape.length ∧
        p.sameInsertion C.retention ∧ p.Passive ∧ K.n+K.k = W.n+W.k+1 ∧
        (∀ a < J.n-X.n, ∀ sh ∈ C.shape, sh.keeps (.ordinary a) (.ordinary a)) ∧
        S.changes = [.promotion (K.d+1) c q none] ∧
        Fin.cast (by rw [dim']) q.directSlot ∉ range p.position ∧
        E.n = l' ∧ E.n+E.k = X.n+X.k ∧ w.Regular K ∧ w.logRemainder K ∧
        E.UnitAt (Q.outputSlot i hQ.slots) ∧ 1 ≤ pw ∧
        Tendsto (Q.hitScale ρ) atTop (𝓝 0) ∧
        (∀ᶠ a in atTop, 0 < Q.hitScale ρ a ∧ Q.hitScale ρ a ≤ 1) ∧
        RoomIn E.anchors.point (Q.hitScale ρ) pw (frozenSlice Q.oldFree E.anchors.point)
          E.field.core.realDomain := by
  obtain ⟨J,K,E,C,S,p,w,l',dim',c,q,pw,hQ,hC,plainS,hS,structuralC,activeC,ins,pass,oneK,
    keep,steps,residual,nE,dimE,reg,log,_,_,_,_,_,_,outUnit,hpw,lim,positive,roomQ⟩ :=
    B.matched_promotion_block_with_maps calculus plain hits structural active i nz l dim same base read R one sign signed room
  exact ⟨J,K,E,C,S,p,w,l',dim',c,q,pw,hQ,hC,plainS,hS,structuralC,activeC,ins,pass,oneK,
    keep,steps,residual,nE,dimE,reg,log,outUnit,hpw,lim,positive,roomQ⟩

#print axioms matched_promotion_block_with_maps

#print axioms RoomIn.smaller_base
#print axioms matched_promotion_block

end Segment
end Hilbert16.CleanRoom
