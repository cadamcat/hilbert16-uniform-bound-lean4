import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LogRemainder
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.PhysicalFloor
import Hilbert16.CleanRoom.PlanValues
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.CenteredChainFloor
import Hilbert16.CleanRoom.Tools.PromotionFloorOverSelection
import Hilbert16.CleanRoom.Tools.PromotionLiftAssembly
import Hilbert16.CleanRoom.Tools.PromotionPhysicalFloorChart
import Hilbert16.CleanRoom.Tools.PromotionPhysicalSectionWidth
import Hilbert16.CleanRoom.Tools.PromotionPlanCoordinateComparison
import Hilbert16.CleanRoom.Tools.PromotionSectionIndex
import Hilbert16.CleanRoom.Tools.PromotionSectionLogFloor
import Hilbert16.CleanRoom.Tools.PromotionSectionPair
import Hilbert16.CleanRoom.Tools.PromotionSectionRealization
import Hilbert16.CleanRoom.Tools.PromotionSectionRowLibrary
import Hilbert16.CleanRoom.Tools.RelativeNearInsertion
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.SelectedFieldsComposition
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # A numerical promotion chosen at the physical reference and realized below

The physical numerical expansion is selected before the lower
quantitative assertion. Its actual retest has a matched zero
section, giving a realized lower numerical plan with the same
inserted flag, exact new inputs and prescribed passive rows.
Source: `05-elimination.tex:120–135,593–605,636–649,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I V G D : Endpoint source} (B : Segment X I V) (δ : NumericalWidth) (v : ℕ → ℕ)

/-- The lower plan inherits its numerical coordinates and passive
row germs from the physical reference on the same selected clock. -/
structure PhysicalLowerPlan where
  physical : FloorPlan G
  lower : FloorPlan I
  time : ℕ → ℕ
  strict : StrictMono time
  physicalOne : physical.OneResidual
  chain : Nonempty (ChainShape physical)
  lowerOne : lower.OneResidual
  physicalRows : Rows physical.extension (fun _ _ => True)
  realizes : lower.Realizes B δ
  clock : lower.extension.subsequence = v ∘ physical.extension.subsequence ∘ time
  scaleCount : lower.extension.scaleCount = physical.extension.scaleCount
  freeCount : lower.extension.freeCount = physical.extension.freeCount
  ordinaryCount : lower.extension.ordinaryCount + 1 = physical.extension.ordinaryCount
  signature : HEq lower.extension.signature physical.extension.signature
  node : HEq lower.extension.oldNode physical.extension.oldNode
  free : HEq lower.free physical.free
  exponent : HEq lower.exponent physical.exponent
  remainder : HEq lower.remainder (physical.remainder.map fun cv =>
    (cv.1,fun j : Fin lower.extension.ordinaryCount => cv.2 (Fin.cast ordinaryCount j.castSucc)))
  row : Rows lower.extension (fun i f => ∃ j : Fin physical.extension.scaleCount,
    i.val = j.val ∧ ∃ g : Space (physical.extension.ordinaryCount-G.n) → ℝ,
      AnalyticAt ℝ g 0 ∧ HEq f g ∧
      ∀ᶠ x in 𝓝 physical.extension.flag.ordinaryLimit, ∀ z, Fin.append x z ∈ physical.extension.flag.chart →
        physical.extension.flag.backgroundValue j (Fin.append x z) = g (additions physical.extension x))
  ordinaryInputs : ∀ᶠ a in atTop, ∀ (i : Fin lower.extension.ordinaryCount) (j : Fin physical.extension.ordinaryCount),
    i.val = j.val → lower.extension.flag.ordinary a i = physical.extension.flag.ordinary (time a) j
  freeInputs : ∀ᶠ a in atTop, ∀ (i : Fin lower.extension.freeCount) (j : Fin physical.extension.freeCount),
    i.val = j.val → lower.extension.flag.sequence.scale a (lower.extension.signature.freeNode i) =
      physical.extension.flag.sequence.scale (time a) (physical.extension.signature.freeNode j)
  exactPhysical : ∀ᶠ a in atTop, physical.value (time a) = δ.value (B.clock (lower.extension.subsequence a))

/-- The selected ambient realization and its immediate lower section
keep the same physical time used by the numerical lower plan. -/
def PhysicalLowerPlan.RealizedChart (R : PhysicalLowerPlan (G := G) B δ v) (D : Endpoint source) : Prop :=
  ∃ (U : Type) (Y : Fin (G.d+1) → RealPacketField U R.physical.extension.signature
      R.physical.extension.ordinaryCount R.physical.extension.flag.ordinaryLimit)
    (A' : PacketRegimeWitness (Y 0).core) (H : StageHistory source Y A')
    (p : Retention G H.endpoint) (t u u' : ℕ → ℕ) (ht : StrictMono t) (hu : StrictMono u)
    (J K : Endpoint source)
    (_old : SectionOf (G.selectAnchors ((R.physical.extension.subsequence ∘ t) ∘ u)
      ((R.physical.extension.strictMono.comp ht).comp hu)) J)
    (new : SectionOf (H.endpoint.selectAnchors u hu) K) (q : Retention J K),
    StrictMono u' ∧ R.time = t ∘ u ∘ u' ∧
    p.node = R.physical.extension.oldNode ∧ p.free = R.physical.free ∧
    p.ordinary = R.physical.extension.retainedOrdinary ∧
    p.LiteralStart (R.physical.extension.subsequence ∘ t) ∧
    R.physical.addedRows (Y 0).core ∧ R.physical.width.Regular H.endpoint ∧
    q.Starts id ∧ p.sameInsertion q ∧ D.SelectedFields J ((R.physical.extension.subsequence ∘ t) ∘ u) ∧
    R.physical.width.Regular (H.endpoint.selectAnchors u hu) ∧
    ∀ᶠ i in atTop,
      let S := H.endpoint.selectAnchors u hu
      R.physical.width.current S (S.anchors.point (S.indexAt K new.2.2.2.1 (u' i))) =
        δ.value (B.clock (R.lower.extension.subsequence i))

private theorem selected_dimensions (v : ℕ → ℕ) (sel : I.SelectedFields D v) : D.n = I.n ∧ D.k = I.k ∧ D.m = I.m := by
  obtain ⟨_,H,rfl,_,_,_⟩ := sel
  exact ⟨rfl,rfl,rfl⟩

private theorem option_map_cast_heq {a a' b b' : ℕ} (sameA : a' = a) (sameB : b' = b)
    (dim : a+1 = b) (dim' : a'+1 = b') {x : Option (ℝ × Space b)} {y : Option (ℝ × Space b')}
    (same : HEq x y) :
    HEq (x.map fun cv => (cv.1,fun j : Fin a => cv.2 (Fin.cast dim j.castSucc)))
      (y.map fun cv => (cv.1,fun j : Fin a' => cv.2 (Fin.cast dim' j.castSucc))) := by
  subst a'
  subst b'
  rw [eq_of_heq same]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6000000 in
/-- The physical reference determines an actual realized numerical
lower plan, including the complete restricted affine remainder,
exact prescribed passive germs, and the composed reference clock. -/
theorem physically_based_lower_plan_with_comparison (sec : SectionOf G D)
    (sel : I.SelectedFields D v) (hv : StrictMono v)
    (physical : ∀ a, |G.anchors.point a sec.transverseIndex| = δ.value (B.clock (v a)))
    (library : RelativePrimitiveNearLibrary source)
    (retest : ∀ (E J : Endpoint source) (g : Retention E.first J), RetestAlong E J g)
    (calculus : Packages.FormulaPacketClosure source) :
    ∃ R : PhysicalLowerPlan (G := G) B δ v, PhysicalLowerPlan.RealizedChart B δ v R D ∧
      ∀ᶠ a in atTop, dist (R.lower.value a) (δ.value (B.clock (R.lower.extension.subsequence a))) ≤
        δ.value (B.clock (R.lower.extension.subsequence a)) / 2 := by
  let width := alongFloor δ (B.clock ∘ v) (B.clock_strict.comp hv)
  let j := Fin.cast sec.1.symm (Fin.last D.n)
  have exactPhysical (a : ℕ) : width.value a = |G.anchors.point a (Fin.castAdd G.k j)| := (physical a).symm
  obtain ⟨R,Rreal,Rperm,Rone,chain,rows,U,Y,A',H,p,t,pw,ht,node,free,ord,points,scales,added,starts,reg,moderate,log,hpw,room,calibrated,height⟩ :=
    physical_floor_chart width j exactPhysical library retest
  let S := H.endpoint
  let s := R.extension.subsequence ∘ t
  have hs : StrictMono s := R.extension.strictMono.comp ht
  have nonident : G ≠ S := by
    intro eq
    have dn := congrArg Endpoint.n eq
    have dk := congrArg Endpoint.k eq
    change G.n = R.extension.ordinaryCount at dn
    change G.k = R.extension.freeCount at dk
    have balance := Rone
    change R.extension.ordinaryCount+R.extension.freeCount = G.n+G.k+1 at balance
    omega
  obtain ⟨chron,_,_,primitive⟩ := starts.resolve_left (fun ⟨eq,_,_⟩ => nonident eq)
  obtain ⟨u,hu,J,K,old,new,q,g,qs,qchron,ins,insg,gs,fields,lowerOrd,transverse⟩ :=
    p.matched_selected_sections sec chron primitive calculus
  let S' := S.selectAnchors u hu
  have dimJ : J.n = I.n ∧ J.k = I.k ∧ J.m = I.m := selected_dimensions (I := I) (D := J) (v := v ∘ s ∘ u) (sel.trans fields)
  have dm : J.m = G.m := by
    have read := old.2.2.2.1.current.choose
    exact read
  obtain ⟨hm,hk,signature,size,f,an,actual,rowLink⟩ := R.physical_rows_on_section H p q rows added node u hu new dm ins
  obtain ⟨w,exp,wreg,wm,wl,wunit,read⟩ := new.mapped_log_width_on_section R.width R.remainder (by cases e : R.remainder <;> simp [FloorPlan.width,e])
  let c : Option (ℝ × Space K.n) := R.remainder.map fun cv => (cv.1,fun z => cv.2 (Fin.cast new.1.symm z.castSucc))
  have unit : w.unit = match c with | none => .const 1 | some (a,v) => .logUnit a v := by
    exact wunit
  obtain ⟨L,u',lm,lk,ln,hu',lclock,lsig,lnode,lfree,lord,lexp,lrem,lscale,lordinary,lvalue,lrows⟩ :=
    q.selected_log_floor_receipt qchron.1 qchron.2.1 f an actual w c unit
  have chosen : I.SelectedFields J (v ∘ s ∘ u) := sel.trans fields
  have strictChosen : StrictMono (v ∘ s ∘ u) := hv.comp (hs.comp hu)
  obtain ⟨Q,qm,qk,qn,qclock,qsig,qflag,qnode,qfree,qord,qexp,qrem,qval,qscale,qordinary,qrows⟩ :=
    over_selected_fields_receipt chosen strictChosen L lrows
  let a := t ∘ u ∘ u'
  have ha : StrictMono a := ht.comp (hu.comp hu')
  have clock : Q.extension.subsequence = v ∘ R.extension.subsequence ∘ a := by
    rw [qclock,lclock]
    rfl
  have dimensions : Q.extension.ordinaryCount+1 = R.extension.ordinaryCount := by
    rw [qn,ln]
    exact new.1.symm
  have one : Q.OneResidual := by
    have ge : G.n = I.n+1 := sec.1.trans (congrArg (·+1) (selected_dimensions (v := v) sel).1)
    have gk : G.k = I.k := sec.2.1.trans (selected_dimensions (v := v) sel).2.1
    have balance := Rone
    change R.extension.ordinaryCount + R.extension.freeCount = G.n+G.k+1 at balance
    change Q.extension.ordinaryCount + Q.extension.freeCount = I.n+I.k+1
    rw [qk,lk,hk]
    omega
  have Rreg : (R.width : StageWidth S').Regular S' := by
    apply Width.regular_of_log S' R.width
    cases e : R.remainder with
    | none => exact Or.inl (by simp [FloorPlan.width,e])
    | some cv => exact Or.inr ⟨cv.1,cv.2,by simp [FloorPlan.width,e]⟩
  have physicalValue : ∀ᶠ i in atTop, R.width.current S' (S'.anchors.point (S'.indexAt K new.2.2.2.1 (u' i))) = δ.value (B.clock (Q.extension.subsequence i)) := by
    rw [new.index_id,clock]
    filter_upwards [(hu.comp hu').tendsto_atTop.eventually calibrated] with i hi
    exact hi
  have physicalCoordinate : ∀ᶠ i in atTop, |S'.anchors.point (S'.indexAt K new.2.2.2.1 (u' i)) new.transverseIndex| = δ.value (B.clock (Q.extension.subsequence i)) := by
    rw [new.index_id,clock]
    filter_upwards [(hu.comp hu').tendsto_atTop.eventually calibrated,(hu.comp hu').tendsto_atTop.eventually height] with i hv' hh
    have axisPos : p.position (Fin.castAdd G.k j) = new.transverseIndex := by
      apply Fin.ext
      have hp := chron.2.1.1 j
      have base : G.n = D.n+1 := sec.1
      have output := new.1
      change (p.ordinary j).val = R.extension.ordinaryCount-G.n+j.val at hp
      change (p.position (Fin.castAdd G.k j)).val = K.n
      rw [Retention.position,Fin.addCases_left,Fin.val_castAdd,hp]
      have jval : j.val = D.n := rfl
      change R.extension.ordinaryCount = K.n+1 at output
      have lo : G.n ≤ H.endpoint.n := by
        simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
      change G.n ≤ R.extension.ordinaryCount at lo
      change R.extension.ordinaryCount-G.n+j.val = K.n
      omega
    change R.width.current S' (S'.anchors.point (u' i)) = |S'.anchors.point (u' i) (p.position (Fin.castAdd G.k j))| at hh
    rw [axisPos] at hh
    exact hh.symm.trans hv'
  have close := Q.selected_physical_section_comparison calculus new u' hu' R.width w Rreg read
    (fun i => (congrFun qval i).trans (lvalue i)) physicalValue physicalCoordinate
  have realized : Q.Realizes B δ := realizes_of_half close
  have rem : HEq Q.remainder (R.remainder.map fun cv => (cv.1,fun j : Fin Q.extension.ordinaryCount => cv.2 (Fin.cast dimensions j.castSucc))) := by
    apply (qrem.trans lrem).trans
    exact option_map_cast_heq (qn.trans ln) rfl new.1.symm dimensions HEq.rfl
  have lowerRows : Rows Q.extension (fun i f => ∃ j : Fin R.extension.scaleCount, i.val = j.val ∧ ∃ g : Space (R.extension.ordinaryCount-G.n) → ℝ,
      AnalyticAt ℝ g 0 ∧ HEq f g ∧ ∀ᶠ x in 𝓝 R.extension.flag.ordinaryLimit, ∀ z, Fin.append x z ∈ R.extension.flag.chart →
        R.extension.flag.backgroundValue j (Fin.append x z) = g (additions R.extension x)) := by
    intro i fresh dep
    obtain ⟨f',an',values,l,f₀,eq,heq,j,readJ,freshJ,depJ,heqJ⟩ := qrows i fresh dep
    obtain ⟨g,anG,heqG,valuesG⟩ := rowLink j freshJ depJ
    exact ⟨f',an',values,Fin.cast hm j,eq.trans readJ,g,anG,heq.trans (heqJ.trans heqG),valuesG⟩
  have exactValue : ∀ᶠ i in atTop, R.value (a i) = δ.value (B.clock (Q.extension.subsequence i)) := by
    rw [clock]
    filter_upwards [(hu.comp hu').tendsto_atTop.eventually calibrated,(hu.comp hu').tendsto_atTop.eventually points,
      (hu.comp hu').tendsto_atTop.eventually scales] with i hcal hp hs
    exact (R.current_value H (u (u' i)) (t (u (u' i))) hp hs).symm.trans hcal
  obtain ⟨ordinaryInputs,freeInputs⟩ := R.coordinates_of_selected_section Q H t u u' hu hu' new
    (qm.trans lm) (qk.trans lk) (qn.trans ln) (qsig.trans lsig)
    (fun a => (qordinary a).trans (lordinary a)) (fun a => (qscale a).trans (lscale a)) points scales
  let plan : PhysicalLowerPlan (G := G) B δ v :=
    ⟨R,Q,a,ha,Rone,chain,one,rows,realized,clock,qm.trans (lm.trans hm),qk.trans (lk.trans hk),dimensions,
    qsig.trans (lsig.trans signature),qnode.trans (lnode.trans (ins.1.trans (heq_of_eq node))),
    qfree.trans (lfree.trans (ins.2.1.trans (heq_of_eq free))),qexp.trans (lexp.trans exp),rem,lowerRows,ordinaryInputs,freeInputs,exactValue⟩
  exact ⟨plan,⟨U,Y,A',H,p,t,u,u',ht,hu,J,K,old,new,q,hu',rfl,node,free,ord,starts,
    added,reg,qs,ins,fields,Rreg,physicalValue⟩,close⟩

theorem physically_based_lower_plan_with_chart (sec : SectionOf G D)
    (sel : I.SelectedFields D v) (hv : StrictMono v)
    (physical : ∀ a, |G.anchors.point a sec.transverseIndex| = δ.value (B.clock (v a)))
    (library : RelativePrimitiveNearLibrary source)
    (retest : ∀ (E J : Endpoint source) (g : Retention E.first J), RetestAlong E J g)
    (calculus : Packages.FormulaPacketClosure source) :
    ∃ R : PhysicalLowerPlan (G := G) B δ v, PhysicalLowerPlan.RealizedChart B δ v R D := by
  obtain ⟨R,realized,_⟩ := physically_based_lower_plan_with_comparison B δ v sec sel hv physical library retest calculus
  exact ⟨R,realized⟩

#print axioms physically_based_lower_plan_with_comparison

/-- The numerical lower plan read from the paired realization. -/
theorem physically_based_lower_plan (sec : SectionOf G D)
    (sel : I.SelectedFields D v) (hv : StrictMono v)
    (physical : ∀ a, |G.anchors.point a sec.transverseIndex| = δ.value (B.clock (v a)))
    (library : RelativePrimitiveNearLibrary source)
    (retest : ∀ (E J : Endpoint source) (g : Retention E.first J), RetestAlong E J g)
    (calculus : Packages.FormulaPacketClosure source) : Nonempty (PhysicalLowerPlan (G := G) B δ v) := by
  obtain ⟨R,_⟩ := physically_based_lower_plan_with_chart B δ v sec sel hv physical library retest calculus
  exact ⟨R⟩

#print axioms physically_based_lower_plan_with_chart

#print axioms physically_based_lower_plan

end Hilbert16.CleanRoom.FloorPlan
