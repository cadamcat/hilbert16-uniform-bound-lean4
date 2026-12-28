import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OrdinaryInverseValue
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.OrdinaryProjection
import Hilbert16.CleanRoom.PromotionDirect
import Hilbert16.CleanRoom.PromotionResponse
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.ReorderNear
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.ThicknessEquation
import Hilbert16.CleanRoom.ThicknessResponse
import Hilbert16.CleanRoom.Tools.OutputNear
import Hilbert16.CleanRoom.Tools.PhysicalSectionInputRead
import Hilbert16.CleanRoom.Tools.PromotionOrdinaryWidth
import Hilbert16.CleanRoom.Tools.PromotionSectionProjection
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RegularPromotionTaylor
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
/-! # The uniform Taylor bound from an actual ordinary lift

At each fixed-free ordinary continuation of the lifted calculation,
project its physical point to the regular chart. Set its transverse
input to zero, and compare the resulting center to the actual
measured lower input. The ordinary replay precision and the regular
width derivative pay the power estimates at these arguments.
Source: `05-elimination.tex:439–493,836–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y W J₀ Z₀ I J D E : Endpoint source} {i : Fin (X.d+1)} {j : Fin (Z₀.d+1)}
  {p l precision : ℕ} {z : Fin Y.n}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4800000 in
/-- The measured lower field bound and the assigned ordinary input
comparison give a common Taylor bound on every genuine ordinary
continuation of the completed ambient lift. -/
theorem ordinary_promotion_taylor_read_at (calculus : Packages.FormulaPacketClosure source)
    {BW : PacketRegimeWitness W.field.core} (HW : StageHistory source W.slots BW)
    {BZ : PacketRegimeWitness Z₀.field.core} (HZ : StageHistory source Z₀.slots BZ)
    (physical : W.Earlier HW.endpoint) (physicalInput : W.inputAt HW.endpoint physical = id)
    {C : Segment HZ.endpoint J D} {L : Layout C e r} (R : LiftRequest HW.endpoint I L)
    (sect : SectionOf W J₀) (pick : J₀.Earlier Z₀) (tail : List Instruction)
    (tailSteps : Z₀.instructions = J₀.instructions ++ tail) (only : ∀ c ∈ tail, c = .select)
    (axisH : axis X i p Y z) (large : 1 < p) (precise : p ≤ precision)
    (b : Space J₀.n) (guess : Space 1) (dim : Y.n = J₀.n+1) (slot : j.val = Y.d+1)
    (start : Y.Earlier W)
    (stored : W.instructions = Y.instructions ++
      [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z p l (p-1))] ++
      Replacement.regular b guess 0 ((PacketFormula.deriv (Fin.last J₀.n))^[p-1]
        (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (J₀.n+1) Y.m Y.k)))
    (lpos : 0 < l) (multiple : ∀ t, 1 ≤ t → t ≤ p → t ∣ l)
    (h : I.Earlier E) (time : ℕ → ℕ) (f : CommonInputs D E R.mode.fresh) (proj : CommonInputs J I 1)
    {d a : ℕ} {c : Space a} {q : Promotion a I.m I.k} {ξ : Fin e}
    (mode : R.mode = .promotion d c q ξ) (equation : R.openingEquation h time)
    (lower : ∀ i, (proj.ordinary i).val = i.val)
    (inputs : R.ordinaryInputs h C.earlier f proj precision)
    (track : Tracks D.anchors.point D.b (f.project ∘ E.anchors.point) time)
    (admit : ∀ᶠ i in atTop, f.project (E.anchors.point i) ∈ D.field.core.realDomain)
    (hits : C.Hits) (w : StageWidth J)
    (width : ∀ x ∈ J.field.core.realDomain,
      w.current J x = R.width.current I (I.inputAt J R.augmented.2.2.2.1 x))
    (fieldAt : ∀ (Z : Endpoint source) (after : E.Earlier Z), after.fixedFree → ∀ᶠ i in atTop,
      0 < w.current J (C.atStart (f.project (E.inputAt Z after (Z.anchors.point i)))) ∧
      |(D.slots (C.outputSlot j hits.slots)).value (f.project (E.inputAt Z after (Z.anchors.point i)))| ≤
        (w.current J (C.atStart (f.project (E.inputAt Z after (Z.anchors.point i))))) ^ (1*(2*l))) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Z : Endpoint source) (after : E.Earlier Z), after.fixedFree →
      ∀ᶠ a in atTop,
        |(Y.slots (Fin.last Y.d)).value
          (Y.inputAt W start (R.retention.project (I.inputAt Z (h.trans after) (Z.anchors.point a))))| ≤
          K * (R.currentPower (h.trans after) a)^p := by
  let jW := Fin.castAdd W.k (Fin.cast sect.1.symm (Fin.last J₀.n))
  have dimZ : J₀.n = Z₀.n := by
    have e := R.center.1
    change W.n = Z₀.n+1 at e
    have e' := sect.1
    omega
  have jEq : R.center.transverseIndex = jW := Fin.ext (by change Z₀.n = J₀.n; exact dimZ.symm)
  have base : W.b = 0 := by
    have h := (Endpoint.restrict_base sect.2.2.2.1 sect.2.2.2.2).1
    have zeros {a b : ℕ} (same : a = b) : HEq (0 : Space a) (0 : Space b) := by
      subst b
      rfl
    exact eq_of_heq (h.trans (zeros sect.1.symm))
  obtain ⟨K,hK,taylor⟩ := regular_promotion_taylor axisH.2.2.1 large precise b guess dim
    axisH.2.2.2.1 sect.1 start stored 1 ((2:ℝ)^p) zero_le_one (by positivity)
  refine ⟨K,hK,?_⟩
  intro Z after fixed
  let ρ := R.currentPower (h.trans after)
  let xE := fun i => E.inputAt Z after (Z.anchors.point i)
  let xI := fun i => I.inputAt Z (h.trans after) (Z.anchors.point i)
  let uW := R.retention.project ∘ xI
  let xW (i : ℕ) := Function.update (uW i) jW 0
  let xD := f.project ∘ xE
  let xJ := C.atStart ∘ xD
  let xK := C.input ∘ xD
  let yW := HW.endpoint.inputAt HZ.endpoint R.center.2.2.2.1 ∘ xK
  obtain ⟨lim,pos,_⟩ := equation.current calculus after
  have signed : R.PromotionEquation h q.sign := by
    unfold LiftRequest.openingEquation at equation
    rwa [mode] at equation
  obtain ⟨tD,hD⟩ := fixed.projection track admit
  change Tracks D.anchors.point D.b xD _ at tD
  change ∀ᶠ i in atTop, xD i ∈ D.field.core.realDomain at hD
  have tJ := C.earlier.tracks tD hD
  have hK' := hD.mono fun i hi => hits.inside hi
  have tK := C.initial.project_tracks tJ
  change Tracks HZ.endpoint.anchors.point HZ.endpoint.b xK _ at tK
  have tY := R.center.2.2.2.1.tracks tK hK'
  have hy : ∀ᶠ i in atTop, yW i ∈ W.field.core.realDomain := hK'.mono fun _ hi => R.center.2.2.2.1.inside _ hi
  have tU := R.starts.project_tracks (h.trans after).tracks_anchors
  change Tracks HW.endpoint.anchors.point HW.endpoint.b uW _ at tU
  have sameFree (i : ℕ) (q : Fin W.k) : yW i (Fin.natAdd W.n q) = uW i (Fin.natAdd W.n q) := by
    have map := R.project_zero_section (xJ i)
    change R.retention.project (R.ordinaryCenter f (xE i)) = yW i at map
    let j := R.retention.free q
    let v := Fin.natAdd I.n j
    have readI : xI i = I.inputAt E h (xE i) := congrFun (Endpoint.inputAt_trans h after) (Z.anchors.point i)
    calc
      _ = R.retention.project (R.ordinaryCenter f (xE i)) (Fin.natAdd HW.endpoint.n q) := congrFun map.symm _
      _ = R.ordinaryCenter f (xE i) v := Fin.append_right _ _ q
      _ = I.inputAt E h (xE i) v := R.ordinaryCenter_free h f (xE i) j
      _ = xI i v := congrFun readI.symm v
      _ = uW i (Fin.natAdd W.n q) := by
        change xI i v = R.retention.project (xI i) (Fin.natAdd HW.endpoint.n q)
        exact (Fin.append_right (fun l : Fin HW.endpoint.n => xI i (Fin.castAdd I.k (R.retention.ordinary l)))
          (fun l : Fin HW.endpoint.k => xI i (Fin.natAdd I.n (R.retention.free l))) q).symm
  have hu : ∀ᶠ i in atTop, uW i ∈ W.field.core.realDomain := by
    filter_upwards [hy,tU.2.1.eventually (W.field.core.ordinaryDomain_open.mem_nhds W.field.core.ordinary_contains)] with i hi ho
    apply (W.field.core.real_domain_product _).mpr
    exact ⟨ho,(funext (sameFree i)) ▸ ((W.field.core.real_domain_product _).mp hi).2⟩
  have noFree (j : Fin W.k) : Fin.natAdd W.n j ≠ jW := by
    intro eq
    have val := congrArg Fin.val eq
    change W.n+j.val = J₀.n at val
    have := sect.1
    omega
  have xFree (i : ℕ) (j : Fin W.k) : xW i (Fin.natAdd W.n j) = uW i (Fin.natAdd W.n j) :=
    Function.update_of_ne (noFree j) _ _
  have tX : Tracks HW.endpoint.anchors.point HW.endpoint.b xW (R.clock ∘ I.indexAt Z (h.trans after)) := by
    refine ⟨tU.1,?_,?_⟩
    · apply tendsto_pi_nhds.mpr
      intro i
      by_cases eq : Fin.castAdd W.k i = jW
      · have hb : W.b i = 0 := by rw [base]; rfl
        change Tendsto (fun a => xW a (Fin.castAdd W.k i)) atTop (𝓝 (W.b i))
        rw [hb]
        refine tendsto_const_nhds.congr fun a => ?_
        rw [eq,show xW a jW = 0 from Function.update_self _ _ _]
      · exact (tendsto_pi_nhds.mp tU.2.1 i).congr fun a => (Function.update_of_ne eq _ _).symm
    · intro ε hε
      filter_upwards [tU.2.2 ε hε] with a ha j
      have eq := xFree a j
      change |xW a (Fin.natAdd W.n j) - HW.endpoint.anchors.point ((R.clock ∘ I.indexAt Z (h.trans after)) a) (Fin.natAdd W.n j)| < ε
      rw [eq]
      exact ha j
  have hx : ∀ᶠ i in atTop, xW i ∈ W.field.core.realDomain := by
    filter_upwards [hu,tX.2.1.eventually (W.field.core.ordinaryDomain_open.mem_nhds W.field.core.ordinary_contains)] with i hi ho
    apply (W.field.core.real_domain_product _).mpr
    exact ⟨ho,(funext (xFree i)).symm ▸ ((W.field.core.real_domain_product _).mp hi).2⟩
  have tX' := physical.tracks tX hx
  have tY' := physical.tracks tY hy
  have tU' := physical.tracks tU hu
  rw [physicalInput,Function.id_comp] at tX' tY' tU'
  have err : ∀ᶠ i in atTop, ∀ j, j ≠ jW → dist (xW i j) (yW i j) ≤ 1 * ρ i^precision := by
    filter_upwards [inputs Z after fixed] with i hi j hj
    rw [one_mul,show xW i j = uW i j from Function.update_of_ne hj _ _]
    change dist (R.retention.project (xI i) j) (HW.endpoint.inputAt HZ.endpoint R.center.2.2.2.1 (C.retention.project (xJ i)) j) ≤ _
    have he := R.retained_ordinary_error lower (xI i) (xJ i) j (by rw [jEq]; exact hj)
    exact he.trans hi
  have val : ∀ᶠ i in atTop, |uW i jW| ≤ ρ i := by
    filter_upwards [pos] with i hp
    change |R.retention.project (xI i) jW| ≤ ρ i
    rw [← jEq,R.project_transverse]
    have opening : xI i R.augmented.transverseIndex = ρ i * lateralSign q.sign :=
      signed.extend after _ (Z.anchors.admissible i)
    rw [opening,abs_mul,abs_of_pos hp]
    have sign : |lateralSign q.sign| = 1 := by cases q.sign <;> norm_num [lateralSign]
    rw [sign,mul_one]
  have widths := R.ordinaryCenter_width calculus mode equation lower
    (inputs.weaken calculus equation (by omega)) after fixed
  have coefficients : ∀ᶠ i in atTop, ∀ q < p,
      |ambientJet (List.replicate q (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value
        (Y.inputAt W start (yW i))| ≤ (2:ℝ)^p * ρ i^(p-q) := by
    filter_upwards [hD,widths,pos,fieldAt Z after fixed] with i hi hw hp hf q hq
    have hJ := C.earlier.inside _ hi
    have widthEq := width (xJ i) hJ
    have upper := hw.2.2
    change R.widthPower (R.ordinaryCenter f (xE i)) ≤ 2*ρ i at upper
    rw [LiftRequest.widthPower,mode,Transverse.power,pow_one] at upper
    change R.width.current I (I.inputAt J R.augmented.2.2.2.1 (xJ i)) ≤ 2*ρ i at upper
    rw [← widthEq] at upper
    obtain ⟨positive,bound⟩ := hf
    have estimate := projected_axis_lower_on_selected_fields HW HZ C hits sect R.center pick tail tailSteps only
      axisH (by omega) b guess dim slot start stored lpos multiple (xD i) hi (w.current J (xJ i)) positive 1 bound q hq
    simp only [one_mul] at estimate
    refine estimate.trans ?_
    calc
      (w.current J (xJ i))^(p-q) ≤ (2*ρ i)^(p-q) := pow_le_pow_left₀ positive.le upper _
      _ = 2^(p-q) * ρ i^(p-q) := mul_pow _ _ _
      _ ≤ (2:ℝ)^p * ρ i^(p-q) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (pow_nonneg hp.le _)
  have free : ∀ᶠ i in atTop, yW i ∈ frozenSlice id xW i := Eventually.of_forall fun i q =>
    (sameFree i q).trans (xFree i q).symm
  have zeroX : ∀ᶠ i in atTop, xW i jW = 0 := Eventually.of_forall fun _ => Function.update_self _ _ _
  have zeroY : ∀ᶠ i in atTop, yW i jW = 0 := Eventually.of_forall fun i => by
    rw [← jEq]
    exact R.center.input_transverse _
  exact taylor tX' tY' tU' hx hy hu free zeroX zeroY ρ pos lim err coefficients
    (Eventually.of_forall fun i j hj => Function.update_of_ne hj _ _) val


set_option backward.isDefEq.respectTransparency false in
/-- The common Taylor bound from a measured lower field bound on the whole
domain. -/
theorem ordinary_promotion_taylor_read (calculus : Packages.FormulaPacketClosure source)
    {BW : PacketRegimeWitness W.field.core} (HW : StageHistory source W.slots BW)
    {BZ : PacketRegimeWitness Z₀.field.core} (HZ : StageHistory source Z₀.slots BZ)
    (physical : W.Earlier HW.endpoint) (physicalInput : W.inputAt HW.endpoint physical = id)
    {C : Segment HZ.endpoint J D} {L : Layout C e r} (R : LiftRequest HW.endpoint I L)
    (sect : SectionOf W J₀) (pick : J₀.Earlier Z₀) (tail : List Instruction)
    (tailSteps : Z₀.instructions = J₀.instructions ++ tail) (only : ∀ c ∈ tail, c = .select)
    (axisH : axis X i p Y z) (large : 1 < p) (precise : p ≤ precision)
    (b : Space J₀.n) (guess : Space 1) (dim : Y.n = J₀.n+1) (slot : j.val = Y.d+1)
    (start : Y.Earlier W)
    (stored : W.instructions = Y.instructions ++
      [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z p l (p-1))] ++
      Replacement.regular b guess 0 ((PacketFormula.deriv (Fin.last J₀.n))^[p-1]
        (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (J₀.n+1) Y.m Y.k)))
    (lpos : 0 < l) (multiple : ∀ t, 1 ≤ t → t ≤ p → t ∣ l)
    (h : I.Earlier E) (time : ℕ → ℕ) (f : CommonInputs D E R.mode.fresh) (proj : CommonInputs J I 1)
    {d a : ℕ} {c : Space a} {q : Promotion a I.m I.k} {ξ : Fin e}
    (mode : R.mode = .promotion d c q ξ) (equation : R.openingEquation h time)
    (lower : ∀ i, (proj.ordinary i).val = i.val)
    (inputs : R.ordinaryInputs h C.earlier f proj precision)
    (track : Tracks D.anchors.point D.b (f.project ∘ E.anchors.point) time)
    (admit : ∀ᶠ i in atTop, f.project (E.anchors.point i) ∈ D.field.core.realDomain)
    (hits : C.Hits) (w : StageWidth J)
    (width : ∀ x ∈ J.field.core.realDomain,
      w.current J x = R.width.current I (I.inputAt J R.augmented.2.2.2.1 x))
    (field : ∀ x ∈ D.field.core.realDomain,
      0 < w.current J (C.atStart x) ∧ |(D.slots (C.outputSlot j hits.slots)).value x| ≤
        (w.current J (C.atStart x)) ^ (1*(2*l))) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Z : Endpoint source) (after : E.Earlier Z), after.fixedFree →
      ∀ᶠ a in atTop,
        |(Y.slots (Fin.last Y.d)).value
          (Y.inputAt W start (R.retention.project (I.inputAt Z (h.trans after) (Z.anchors.point a))))| ≤
          K * (R.currentPower (h.trans after) a)^p :=
  ordinary_promotion_taylor_read_at calculus HW HZ physical physicalInput R sect pick tail tailSteps only axisH large
    precise b guess dim slot start stored lpos multiple h time f proj mode equation lower inputs track admit hits w
    width
    (fun Z after fixed => by
      obtain ⟨_,hD⟩ := fixed.projection track admit
      exact hD.mono fun i hi => field _ hi)

set_option backward.isDefEq.respectTransparency false in
/-- The common Taylor bound from a measured lower field bound near the anchors,
when the lift's anchors project exactly to the lower anchors: a fixed-free
continuation has the free inputs of an anchor, and its ordinary inputs tend to
the base. -/
theorem ordinary_promotion_taylor_read_box (calculus : Packages.FormulaPacketClosure source)
    {BW : PacketRegimeWitness W.field.core} (HW : StageHistory source W.slots BW)
    {BZ : PacketRegimeWitness Z₀.field.core} (HZ : StageHistory source Z₀.slots BZ)
    (physical : W.Earlier HW.endpoint) (physicalInput : W.inputAt HW.endpoint physical = id)
    {C : Segment HZ.endpoint J D} {L : Layout C e r} (R : LiftRequest HW.endpoint I L)
    (sect : SectionOf W J₀) (pick : J₀.Earlier Z₀) (tail : List Instruction)
    (tailSteps : Z₀.instructions = J₀.instructions ++ tail) (only : ∀ c ∈ tail, c = .select)
    (axisH : axis X i p Y z) (large : 1 < p) (precise : p ≤ precision)
    (b : Space J₀.n) (guess : Space 1) (dim : Y.n = J₀.n+1) (slot : j.val = Y.d+1)
    (start : Y.Earlier W)
    (stored : W.instructions = Y.instructions ++
      [.absorb ((PacketFormula.base (Fin.last Y.d) : PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z p l (p-1))] ++
      Replacement.regular b guess 0 ((PacketFormula.deriv (Fin.last J₀.n))^[p-1]
        (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (J₀.n+1) Y.m Y.k)))
    (lpos : 0 < l) (multiple : ∀ t, 1 ≤ t → t ≤ p → t ∣ l)
    (h : I.Earlier E) (time : ℕ → ℕ) (f : CommonInputs D E R.mode.fresh) (proj : CommonInputs J I 1)
    {d a : ℕ} {c : Space a} {q : Promotion a I.m I.k} {ξ : Fin e}
    (mode : R.mode = .promotion d c q ξ) (equation : R.openingEquation h time)
    (lower : ∀ i, (proj.ordinary i).val = i.val)
    (inputs : R.ordinaryInputs h C.earlier f proj precision)
    (track : Tracks D.anchors.point D.b (f.project ∘ E.anchors.point) time)
    (exactIn : ∀ᶠ i in atTop, f.project (E.anchors.point i) = D.anchors.point (time i))
    (admit : ∀ᶠ i in atTop, f.project (E.anchors.point i) ∈ D.field.core.realDomain)
    (hits : C.Hits) (w : StageWidth J)
    (width : ∀ x ∈ J.field.core.realDomain,
      w.current J x = R.width.current I (I.inputAt J R.augmented.2.2.2.1 x))
    (field : C.OutputNear (C.outputSlot j hits.slots) w (1*(2*l))) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Z : Endpoint source) (after : E.Earlier Z), after.fixedFree →
      ∀ᶠ a in atTop,
        |(Y.slots (Fin.last Y.d)).value
          (Y.inputAt W start (R.retention.project (I.inputAt Z (h.trans after) (Z.anchors.point a))))| ≤
          K * (R.currentPower (h.trans after) a)^p := by
  refine ordinary_promotion_taylor_read_at calculus HW HZ physical physicalInput R sect pick tail tailSteps only axisH large
    precise b guess dim slot start stored lpos multiple h time f proj mode equation lower inputs track admit hits w
    width ?_
  intro Z after fixed
  obtain ⟨r, hr, box⟩ := field
  obtain ⟨tD, hD⟩ := fixed.projection track admit
  have late : Tendsto (time ∘ E.indexAt Z after) atTop atTop := tD.1
  have inBall : ∀ᶠ i in atTop,
      D.field.ordinaryInput (f.project (E.inputAt Z after (Z.anchors.point i))) ∈ ball D.b r :=
    tD.2.1.eventually (ball_mem_nhds D.b hr)
  have freeEq : ∀ᶠ i in atTop, D.field.freeInput (f.project (E.inputAt Z after (Z.anchors.point i))) =
      D.field.freeInput (D.anchors.point (time (E.indexAt Z after i))) := by
    filter_upwards [(Endpoint.indexAt_strictMono after).tendsto_atTop.eventually exactIn] with i hi
    rw [← hi]
    funext q
    simp only [RealPacketField.freeInput, CommonInputs.project, Fin.append_right]
    exact congrFun (fixed i) (Fin.cast f.free.symm q)
  filter_upwards [late.eventually box, hD, inBall, freeEq] with i hb hi hball hfree
  exact hb _ hi hfree hball

#print axioms ordinary_promotion_taylor_read_at
#print axioms ordinary_promotion_taylor_read
#print axioms ordinary_promotion_taylor_read_box

end Hilbert16.CleanRoom.InductionCases
