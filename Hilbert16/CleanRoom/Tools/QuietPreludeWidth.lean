import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticBox
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.KnownOrder
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.MoveRegime
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.RegimeTransfer
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreExtend
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.StoreStep
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CoarseLeadingSelection
import Hilbert16.CleanRoom.Tools.QuietPreludeCompose
import Hilbert16.CleanRoom.Transport
import Hilbert16.CleanRoom.WidthScale
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The named width before the zero section

Store the regular unit on the ordinary ambient chart, choose an
admitted tail, and then take its literal zero section. These are
quiet changes before the first pending coordinate replacement.
Source: `05-elimination.tex:636–659,870–898`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Endpoint

set_option backward.isDefEq.respectTransparency false in
/-- A named scalar multiplier has no inverted divisor in its
exposed unit formula. -/
theorem named_width_moderate (U : Endpoint source) (w : StageWidth U)
    (i : Fin (U.d+1)) (named : w.unit=.base i) : w.moderateUnit U := by
  have nonneg : ∀ γ ∈ (w.unit.exposed U.instructions).exponents, 0 ≤ exponentOfCoordinates U.m γ := by
    rw [named]
    unfold PacketFormula.exposed
    simp only [PacketFormula.expose]
    split
    · rename_i γ read
      have pos := U.named_order i γ read
      simp [PacketFormula.exponents,PacketFormula.products,PacketFormula.innerExponents,pos]
    · simp [PacketFormula.exponents,PacketFormula.products,PacketFormula.innerExponents,exponentOfCoordinates_zero]
  intro γ mem neg
  exact (not_lt.mpr (nonneg γ mem) neg).elim

set_option backward.isDefEq.respectTransparency false in
/-- Read the regular named width at this particular permitted store. -/
theorem quiet_store_width_unit_of_paid (U : Endpoint source) (v : StageWidth U) (regular : v.Regular U)
    (adm : Stage.wellFormed U.slots U.anchors v.unit)
    (ok : (U.history.packet v.unit).isSome) (pos : ((U.history.packet v.unit).get ok).Positive)
    (can : Stage.canStore U.slots U.anchors v.unit ok) :
    let H := U.history.absorb v.unit adm ok pos can
    let S := U.history.storeSegment v.unit adm ok pos can
    let w : StageWidth H.endpoint := ⟨v.exponent,v.strict,.base (Fin.last (U.d+1))⟩
    S.Plain ∧ S.Hits ∧ S.changes=[.store v.unit] ∧ S.atStart=id ∧
      w.exponent=v.exponent ∧ w.unit=.base (Fin.last (U.d+1)) ∧ w.Regular H.endpoint ∧
      EqOn (w.current H.endpoint) (v.current U) H.endpoint.field.core.realDomain := by
  obtain ⟨_,bounded,c,hc,lim⟩ := regular
  let H := U.history.absorb v.unit adm ok pos can
  let E := H.endpoint
  let S := U.history.storeSegment v.unit adm ok pos can
  let w : StageWidth E := ⟨v.exponent,v.strict,.base (Fin.last (U.d+1))⟩
  have plain := U.history.storeSegment_plain v.unit adm ok pos can
  have hits := U.history.storeSegment_hits v.unit adm ok pos can
  have input := U.history.storeSegment_input v.unit adm ok pos can
  have atStart : S.atStart=id := plain.input.symm.trans input
  have read (x : Space (U.n+U.k)) (hx : x ∈ E.field.core.realDomain) :
      E.history.value w.unit x=U.history.value v.unit x :=
    U.history.store_last_value v.unit adm ok pos can x hx
  have r : (H.packet w.unit).isSome := rfl
  have newPos : ((H.packet w.unit).get r).Positive := H.positive (Fin.last (U.d+1))
  have newBound := (H.packet_result w.unit (Option.some_get r).symm).boundedNear_of_positive newPos
  have values (a : ℕ) : E.anchors.point a=U.anchors.point (S.index a) := by
    have e := hits.exact_hit a
    rw [input] at e
    exact e
  have newLim : Tendsto (H.value w.unit ∘ E.anchors.point) atTop (𝓝 c) := by
    refine (lim.comp hits.strict.tendsto_atTop).congr fun a => ?_
    change U.history.value v.unit (U.anchors.point (S.index a))=H.value w.unit (E.anchors.point a)
    rw [← values a]
    exact (read _ (E.anchors.admissible a)).symm
  have width : EqOn (w.current E) (v.current U) E.field.core.realDomain := by
    intro x hx
    rw [Width.current_product,Width.current_product,read x hx]
    have scale : E.field.scale x=U.field.scale x := by
      funext j
      have sub := hits.current x hx j
      rw [input,plain.oldNode] at sub
      exact sub
    rw [RealPacketField.monomial,RealPacketField.monomial,scale]
    rfl
  exact ⟨plain,hits,rfl,atStart,rfl,rfl,⟨trivial,newBound,c,hc,newLim⟩,width⟩

set_option backward.isDefEq.respectTransparency false in
/-- Calculate the width unit as a new named positive slot, keeping
its actual value and its limiting regularity. -/
theorem quiet_store_width_unit (U : Endpoint source) (calculus : Packages.FormulaPacketClosure source)
    (v : StageWidth U) (regular : v.Regular U) :
    ∃ (Y : Fin (U.d+2) → RealPacketField U.Tag U.F U.n U.b)
      (B : PacketRegimeWitness (Y 0).core) (H : StageHistory source Y B)
      (S : Segment U U H.endpoint) (w : StageWidth H.endpoint),
      S.Plain ∧ S.Hits ∧ S.changes=[.store v.unit] ∧ S.atStart=id ∧
      w.exponent=v.exponent ∧ w.unit=.base (Fin.last (U.d+1)) ∧ w.Regular H.endpoint ∧
      EqOn (w.current H.endpoint) (v.current U) H.endpoint.field.core.realDomain := by
  obtain ⟨adm,bounded,c,hc,lim⟩ := regular
  obtain ⟨ok,result,pay⟩ := (calculus.1 U).1 v.unit adm
  have pos := result.2.2.2 bounded
  obtain ⟨can,_⟩ := pay pos
  let H := U.history.absorb v.unit adm ok pos can
  let S := U.history.storeSegment v.unit adm ok pos can
  let w : StageWidth H.endpoint := ⟨v.exponent,v.strict,.base (Fin.last (U.d+1))⟩
  exact ⟨_,_,H,S,w,U.quiet_store_width_unit_of_paid v ⟨adm,bounded,c,hc,lim⟩ adm ok pos can⟩

end Endpoint

namespace StageHistory

variable {Tag : Type} {M K d a : ℕ} {G : FlagSignature M K}
  {Y : Fin (d+1) → RealPacketField Tag G (a+1) 0} {B : PacketRegimeWitness (Y 0).core}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The named scalar at an immediate zero section has exactly the
same limiting positive unit and strict width exponent. -/
theorem section_named_width (H : StageHistory source Y B) (w : StageWidth H.endpoint)
    (reg : w.Regular H.endpoint) (i : Fin (d+1)) (named : w.unit=.base i)
    (ok : ((Move.section a).calculate Y).isSome)
    (points : RegimeAt ((Move.section a).slots Y ok 0).core ((Move.section a).sample K B.point)) :
    let J := H.move (Move.section a) ok points
    let h := H.move_earlier (Move.section a) ok points
    ∃ u : StageWidth J.endpoint, u.exponent=w.exponent ∧ u.Regular J.endpoint ∧ u.moderateUnit J.endpoint ∧
      EqOn (u.current J.endpoint) (w.current H.endpoint ∘ H.endpoint.inputAt J.endpoint h) J.endpoint.field.core.realDomain := by
  intro J h
  let u : StageWidth J.endpoint := ⟨w.exponent,w.strict,.base i⟩
  have read (x : Space (a+K)) (hx : x ∈ J.endpoint.field.core.realDomain) :
      J.value u.unit x=H.value w.unit (H.endpoint.inputAt J.endpoint h x) := by
    change ((Move.section a).slots Y ok i).value x=H.value w.unit (H.endpoint.inputAt J.endpoint h x)
    rw [named]
    exact h.slot i i rfl x hx
  obtain ⟨adm,bounded,c,hc,lim⟩ := reg
  have oldOk : (H.packet w.unit).isSome := by rw [named]; rfl
  have former (W : PacketRegimeWitness (Y 0).core) : Tendsto (H.value w.unit ∘ W.point) atTop (𝓝 c) := by
    have conv := H.tendsto_on_regime w.unit oldOk bounded B true
    have same := tendsto_nhds_unique conv (Complex.continuous_ofReal.continuousAt.tendsto.comp lim)
    have all := H.tendsto_on_regime w.unit oldOk bounded W true
    rw [same] at all
    exact Complex.continuous_re.continuousAt.tendsto.comp all
  let x := H.endpoint.inputAt J.endpoint h ∘ J.endpoint.anchors.point
  have map : H.endpoint.inputAt J.endpoint h = (Move.section a).input K :=
    H.move_inputAt (Move.section a) ok points h
  have ord : Tendsto (fun q j => x q (Fin.castAdd K j)) atTop (𝓝 (0 : Space (a+1))) := by
    apply tendsto_pi_nhds.mpr
    intro j
    change Tendsto (fun q => H.endpoint.inputAt J.endpoint h (J.endpoint.anchors.point q)
      (Fin.castAdd K j)) atTop (𝓝 (0 : ℝ))
    rw [map]
    induction j using Fin.lastCases with
    | last =>
      simpa only [Move.input,Move.insert,Fin.append_left,Fin.snoc_last] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    | cast j =>
      have conv := tendsto_pi_nhds.mp J.endpoint.anchors.ordinary_converges j
      change Tendsto (fun q => J.endpoint.anchors.point q (Fin.castAdd K j)) atTop (𝓝 (0 : ℝ)) at conv
      simpa only [Move.input,Move.insert,Fin.append_left,Fin.snoc_castSucc] using conv
  have free (q : ℕ) (j : Fin K) : x q (Fin.natAdd (a+1) j)=J.endpoint.anchors.point q (Fin.natAdd a j) := by
    change H.endpoint.inputAt J.endpoint h (J.endpoint.anchors.point q) (Fin.natAdd (a+1) j) = _
    rw [map]
    simp only [Move.input,Move.insert,Fin.append_right]
  obtain ⟨t,ht,W,eq⟩ := regimeAt_of_free J.endpoint.anchors (Y 0).core x
    (fun q => h.inside _ (J.endpoint.anchors.admissible q)) ord free
  have subLim : Tendsto (fun q => J.value u.unit (J.endpoint.anchors.point (t q))) atTop (𝓝 c) := by
    have moved := former W
    rw [eq] at moved
    exact moved.congr fun q => (read _ (J.endpoint.anchors.admissible (t q))).symm
  have newOk : (J.packet u.unit).isSome := rfl
  have newBound := (J.packet_result u.unit (Option.some_get newOk).symm).boundedNear_of_positive (J.positive i)
  have conv := J.tendsto_on_regime u.unit newOk newBound J.endpoint.anchors true
  have same := tendsto_nhds_unique (conv.comp ht.tendsto_atTop) (Complex.continuous_ofReal.continuousAt.tendsto.comp subLim)
  rw [same] at conv
  have limit : Tendsto (J.value u.unit ∘ J.endpoint.anchors.point) atTop (𝓝 c) :=
    Complex.continuous_re.continuousAt.tendsto.comp conv
  have regular : u.Regular J.endpoint := ⟨trivial,newBound,c,hc,limit⟩
  refine ⟨u,rfl,regular,J.endpoint.named_width_moderate u i rfl,?_⟩
  intro x hx
  rw [Function.comp_apply,Width.current_product,Width.current_product]
  change J.value u.unit x * J.endpoint.field.monomial (exponentOfCoordinates M u.exponent) x =
    H.value w.unit (H.endpoint.inputAt J.endpoint h x) *
      H.endpoint.field.monomial (exponentOfCoordinates M w.exponent) (H.endpoint.inputAt J.endpoint h x)
  rw [read x hx]
  have scale : (J.endpoint.field).scale x=(H.endpoint.field).scale (H.endpoint.inputAt J.endpoint h x) := by
    obtain ⟨same,values⟩ := h.current
    funext j
    have eq := values x hx j
    change H.endpoint.field.scale (H.endpoint.inputAt J.endpoint h x) (Fin.cast same j)=J.endpoint.field.scale x j at eq
    rw [Fin.cast_eq_self] at eq
    exact eq.symm
  rw [RealPacketField.monomial,RealPacketField.monomial,scale]
  rfl

end StageHistory

namespace Endpoint

variable {U : Endpoint source}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6000000 in
/-- The named-store prelude is an actual finite part of the ordinary
history, followed by its immediate zero section. Both current
widths retain the prescribed exact value and strict exponent. -/
theorem width_section_after_store (calculus : Packages.FormulaPacketClosure source)
    (w : StageWidth U) (regular : w.Regular U) {a : ℕ} (dim : U.n=a+1) (zero : U.b=0) :
    ∃ (K J : Endpoint source) (Q : Segment U U K) (sec : SectionOf K J)
      (v : StageWidth K) (u : StageWidth J),
      Q.Plain ∧ Q.Hits ∧ Q.QuietPrelude 0 Q.changes.length ∧ Q.changes.length=2 ∧
      K=Q.stage Q.changes.length ∧ K.d=U.d+1 ∧ HEq v.exponent w.exponent ∧ HEq u.exponent w.exponent ∧
      v.Regular K ∧ v.moderateUnit K ∧ u.Regular J ∧ u.moderateUnit J ∧
      EqOn (v.current K) (w.current U ∘ Q.atStart) K.field.core.realDomain ∧
      EqOn (u.current J) (v.current K ∘ K.inputAt J sec.2.2.2.1) J.field.core.realDomain := by
  rcases U with ⟨Tag,M,F,N,d,G,c,Y,B,H⟩
  change N=a+1 at dim
  subst N
  change c=0 at zero
  subst c
  let U := H.endpoint
  obtain ⟨Y',B',H',P,w',plain,hits,steps,input,exp,named,reg,read⟩ := U.quiet_store_width_unit calculus w regular
  let move := Move.section a
  obtain ⟨ok,_⟩ := (calculus.1 H'.endpoint).2.1 move
  obtain ⟨s,hs,points⟩ := Move.section_samples B' ok
  let H'' := H'.subsequence s hs
  let K := H''.endpoint
  let S := Segment.selectPrefix H'.endpoint s hs
  let Q := P.extend S
  let J := H''.move move ok points
  have sec : SectionOf K J.endpoint := ⟨rfl,rfl,rfl,H''.move_earlier move ok points,H''.move_instructions move ok points⟩
  let v : StageWidth K := w'
  have regV : v.Regular K := H'.width_regular_subsequence s hs w' reg
  have paidV := K.named_width_moderate v (Fin.last (U.d+1)) named
  obtain ⟨u,expU,regU,paidU,widthU⟩ := H''.section_named_width v regV (Fin.last (U.d+1)) named ok points
  have width : EqOn (v.current K) (w.current U ∘ Q.atStart) K.field.core.realDomain := by
    intro x hx
    have read₂ := read (S.earlier.inside x hx)
    change v.current K x=w.current U (Q.atStart x)
    rw [Segment.extend_atStart,Function.comp_apply,input,id_eq]
    have sel : S.atStart=id := H'.subsequence_inputAt s hs S.earlier
    rw [sel,id_eq]
    change w'.current H'.endpoint (S.atStart x) = w.current U (S.atStart x) at read₂
    rw [sel,id_eq] at read₂
    exact read₂
  have list : Q.changes=[.store w.unit,.select] := by
    change (P.extend S).changes=[.store w.unit,.select]
    rw [Segment.extend_changes,steps]
    rfl
  have quiet : Q.QuietPrelude 0 Q.changes.length := by
    refine ⟨Nat.zero_le _,le_rfl,?_⟩
    rw [List.drop_zero,Nat.sub_zero,List.take_length,list]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨rfl,by intro h; cases h⟩
    · obtain rfl := List.mem_singleton.mp hc
      exact ⟨rfl,by intro h; cases h⟩
  exact ⟨K,J.endpoint,Q,sec,v,u,plain,hits.extend (Segment.selectPrefix_hits H'.endpoint s hs) ⟨rfl,rfl⟩,
    quiet,by rw [list]; rfl,Q.stage_last.symm,rfl,heq_of_eq exp,heq_of_eq (expU.trans exp),regV,paidV,regU,paidU,width,widthU⟩

/-- The selected named width occupies the actual prelude after an
already completed active block, with the literal section at the
end of the prelude. -/
theorem width_section_after_prefix {X I : Endpoint source} (C : Segment X I U)
    (calculus : Packages.FormulaPacketClosure source) (w : StageWidth U) (regular : w.Regular U)
    {a : ℕ} (dim : U.n=a+1) (zero : U.b=0) :
    ∃ (K J : Endpoint source) (Q : Segment U U K) (sec : SectionOf K J)
      (v : StageWidth K) (u : StageWidth J),
      (C.extend Q).QuietPrelude C.changes.length (C.extend Q).changes.length ∧
      U=(C.extend Q).stage C.changes.length ∧ K=(C.extend Q).stage (C.extend Q).changes.length ∧
      v.Regular K ∧ v.moderateUnit K ∧ u.Regular J ∧ u.moderateUnit J ∧
      EqOn (v.current K) (w.current U ∘ Q.atStart) K.field.core.realDomain ∧
      EqOn (u.current J) (v.current K ∘ K.inputAt J sec.2.2.2.1) J.field.core.realDomain := by
  obtain ⟨K,J,Q,sec,v,u,plain,hits,quiet,len,stage,count,expV,expU,regV,paidV,regU,paidU,width,center⟩ :=
    width_section_after_store calculus w regular dim zero
  exact ⟨K,J,Q,sec,v,u,C.quiet_continuation Q quiet,
    ((C.extend_stage Q le_rfl).trans C.stage_last).symm,(C.extend Q).stage_last.symm,
    regV,paidV,regU,paidU,width,center⟩

#print axioms named_width_moderate
#print axioms quiet_store_width_unit_of_paid
#print axioms quiet_store_width_unit
#print axioms StageHistory.section_named_width
#print axioms width_section_after_store
#print axioms width_section_after_prefix

end Endpoint
end Hilbert16.CleanRoom
