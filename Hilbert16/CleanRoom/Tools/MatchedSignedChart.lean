import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CoarseIdentity
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.DirectChainSensitivity
import Hilbert16.CleanRoom.Tools.DirectPromotionWidth
import Hilbert16.CleanRoom.Tools.DirectSignedFloor
import Hilbert16.CleanRoom.Tools.PrimitiveRowModels
import Hilbert16.CleanRoom.Tools.PromotionLiftAssembly
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.UnitOrders
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The signed coordinate on its matched retest

A one-degree numerical extension and its retested reference room
preserve the last physical coordinate in its last ordinary slot.
The selected value of the reference width is the prescribed signed
value on the same anchors. Source: `05-elimination.tex:100–117,627–635,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {W K : Endpoint source}

/-- The affine log remainder has no inverted divisor. -/
theorem Width.moderate_of_log (w : StageWidth K) (log : w.logRemainder K) : w.moderateUnit K := by
  rcases log with eq | ⟨c,v,eq⟩
  · unfold Width.moderateUnit
    rw [eq]
    exact PacketFormula.moderateDivisors_of_zero _ (PacketFormula.zero_const_orders _ 1) _ _
  · unfold Width.moderateUnit
    rw [eq]
    exact PacketFormula.moderateDivisors_of_zero _ (PacketFormula.zero_log_orders _ c v) _ _

/-- The last physical ordinary coordinate stays last under a passive
augmentation of the ordinary block. -/
theorem Retention.Passive.last_coordinate {p : Retention W K} (pass : p.Passive)
    (l l' : ℕ) (dim : W.n = l+1) (dim' : K.n = l'+1) :
    p.ordinary (Fin.cast dim.symm (Fin.last l)) = Fin.cast dim'.symm (Fin.last l') := by
  have card : W.n ≤ K.n := by
    have bound := Fintype.card_le_of_injective p.ordinary p.ordinary.injective
    rw [Fintype.card_fin,Fintype.card_fin] at bound
    exact bound
  apply Fin.ext
  have h := pass.1 (Fin.cast dim.symm (Fin.last l))
  rw [Fin.val_cast] at h
  change (p.ordinary (Fin.cast dim.symm (Fin.last l))).val = l'
  change (p.ordinary (Fin.cast dim.symm (Fin.last l))).val = K.n-W.n+l at h
  omega

namespace FloorPlan

/-- The defining reference width always has an affine log remainder. -/
theorem width_logRemainder (R : FloorPlan W) {U : Type}
    {Y : Fin (W.d+1) → RealPacketField U R.extension.signature R.extension.ordinaryCount R.extension.flag.ordinaryLimit}
    {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B) :
    R.width.logRemainder H.endpoint := by
  cases h : R.remainder with
  | none => exact Or.inl (by simp only [width,h]; rfl)
  | some cv => exact Or.inr ⟨cv.1,cv.2,by simp only [width,h]; rfl⟩

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected retest of a one-degree signed reference has its
actual regular width and power room at the last ordinary input. -/
theorem matched_signed_chart_with_sensitivity_and_rows (R : FloorPlan W) (one : R.OneResidual)
    (l : ℕ) (dim : W.n = l+1) (base : W.b = 0) (sign : Bool)
    (signed : ∀ a, R.value a * lateralSign sign =
      W.anchors.point (R.extension.subsequence a) (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l))))
    (room : R.initialRoom) :
    ∃ (K : Endpoint source) (p : Retention W K) (s : ℕ → ℕ) (l' : ℕ) (dim' : K.n = l'+1)
      (w : StageWidth K) (pw : ℕ),
      p.PrimitiveRowModels ∧ p.chronological s ∧
      (∃ (g : Retention W.first K.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g) ∧
      K.n+K.k = W.n+W.k+1 ∧ K.b (Fin.cast dim'.symm (Fin.last l')) = 0 ∧
      w.Regular K ∧ w.logRemainder K ∧
      (∀ᶠ a in atTop, K.anchors.point a (Fin.castAdd K.k (Fin.cast dim'.symm (Fin.last l'))) =
        w.current K (K.anchors.point a) * lateralSign sign) ∧
      1 ≤ pw ∧ RoomIn K.anchors.point (w.current K ∘ K.anchors.point) pw
        (frozenSlice p.free K.anchors.point) K.field.core.realDomain ∧
      (R.ChainSensitivity → ∀ ξ ∉ range p.position, ∀ᶠ a in atTop,
        w.current K (K.anchors.point a) / 2 ≤
          |fderiv ℝ (w.current K) (K.anchors.point a) (Pi.single ξ 1)|) := by
  obtain ⟨U,d,Y,B,H,p,t,ht,node,free,ordinary,points,scales,primitiveRows,start,regular,width,rooms⟩ := room
  have count : W.d = d := start.count
  subst d
  have added := R.addedRows_of_primitive_start H p node start.starts primitiveRows
  let K := H.endpoint
  let w : StageWidth K := R.width
  have log : w.logRemainder K := R.width_logRemainder H
  have balance : K.n+K.k = W.n+W.k+1 := one
  have card : W.n ≤ K.n := by
    have bound := Fintype.card_le_of_injective p.ordinary p.ordinary.injective
    rw [Fintype.card_fin,Fintype.card_fin] at bound
    exact bound
  have pos : 0 < K.n := by omega
  obtain ⟨l',dim'⟩ : ∃ l', K.n = l'+1 := ⟨K.n-1,by omega⟩
  have realStart : p.chronological (R.extension.subsequence ∘ t) ∧
      ∃ (g : Retention W.first K.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g := by
    rcases start with ⟨eq,_,_⟩ | ⟨chron,_,_,primitive⟩
    · have eqn := congrArg Endpoint.n eq
      have eqk := congrArg Endpoint.k eq
      change W.n = K.n at eqn
      change W.k = K.k at eqk
      omega
    · exact ⟨chron,primitive⟩
  obtain ⟨pw,hpw,roomK⟩ := rooms w rfl regular (w.moderate_of_log log)
  have last := realStart.1.2.1.last_coordinate l l' dim dim'
  have zero : K.b (Fin.cast dim'.symm (Fin.last l')) = 0 := by
    rw [← last,p.base,base]
    rfl
  have hit : ∀ᶠ a in atTop, K.anchors.point a (Fin.castAdd K.k (Fin.cast dim'.symm (Fin.last l'))) =
      w.current K (K.anchors.point a) * lateralSign sign := by
    filter_upwards [realStart.1.1.2.1,width] with a hit eq
    have read := congrFun hit (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l)))
    rw [Retention.project,Fin.append_left,last] at read
    change K.anchors.point a (Fin.castAdd K.k (Fin.cast dim'.symm (Fin.last l'))) = _ at read
    exact read.trans ((signed (t a)).symm.trans (congrArg (· * lateralSign sign) eq.symm))
  refine ⟨K,p,R.extension.subsequence ∘ t,l',dim',w,pw,R.primitiveRowModels_at_start H p node primitiveRows,realStart.1,realStart.2,balance,zero,regular,log,hit,hpw,roomK,?_⟩
  intro sensitivity
  exact sensitivity H p (R.extension.subsequence ∘ t) realStart.1 realStart.2 node free ordinary added regular

theorem matched_signed_chart_with_sensitivity (R : FloorPlan W) (one : R.OneResidual)
    (l : ℕ) (dim : W.n = l+1) (base : W.b = 0) (sign : Bool)
    (signed : ∀ a, R.value a * lateralSign sign =
      W.anchors.point (R.extension.subsequence a) (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l))))
    (room : R.initialRoom) :
    ∃ (K : Endpoint source) (p : Retention W K) (s : ℕ → ℕ) (l' : ℕ) (dim' : K.n = l'+1)
      (w : StageWidth K) (pw : ℕ),
      p.chronological s ∧
      (∃ (g : Retention W.first K.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g) ∧
      K.n+K.k = W.n+W.k+1 ∧ K.b (Fin.cast dim'.symm (Fin.last l')) = 0 ∧
      w.Regular K ∧ w.logRemainder K ∧
      (∀ᶠ a in atTop, K.anchors.point a (Fin.castAdd K.k (Fin.cast dim'.symm (Fin.last l'))) =
        w.current K (K.anchors.point a) * lateralSign sign) ∧
      1 ≤ pw ∧ RoomIn K.anchors.point (w.current K ∘ K.anchors.point) pw
        (frozenSlice p.free K.anchors.point) K.field.core.realDomain ∧
      (R.ChainSensitivity → ∀ ξ ∉ range p.position, ∀ᶠ a in atTop,
        w.current K (K.anchors.point a) / 2 ≤
          |fderiv ℝ (w.current K) (K.anchors.point a) (Pi.single ξ 1)|) := by
  obtain ⟨K,p,s,l',dim',w,pw,_,rest⟩ :=
    R.matched_signed_chart_with_sensitivity_and_rows one l dim base sign signed room
  exact ⟨K,p,s,l',dim',w,pw,rest⟩

/-- The actual selected signed chart and its power room. -/
theorem matched_signed_chart (R : FloorPlan W) (one : R.OneResidual)
    (l : ℕ) (dim : W.n = l+1) (base : W.b = 0) (sign : Bool)
    (signed : ∀ a, R.value a * lateralSign sign =
      W.anchors.point (R.extension.subsequence a) (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l))))
    (room : R.initialRoom) :
    ∃ (K : Endpoint source) (p : Retention W K) (s : ℕ → ℕ) (l' : ℕ) (dim' : K.n = l'+1)
      (w : StageWidth K) (pw : ℕ),
      p.chronological s ∧
      (∃ (g : Retention W.first K.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g) ∧
      K.n+K.k = W.n+W.k+1 ∧ K.b (Fin.cast dim'.symm (Fin.last l')) = 0 ∧
      w.Regular K ∧ w.logRemainder K ∧
      (∀ᶠ a in atTop, K.anchors.point a (Fin.castAdd K.k (Fin.cast dim'.symm (Fin.last l'))) =
        w.current K (K.anchors.point a) * lateralSign sign) ∧
      1 ≤ pw ∧ RoomIn K.anchors.point (w.current K ∘ K.anchors.point) pw
        (frozenSlice p.free K.anchors.point) K.field.core.realDomain := by
  obtain ⟨K,p,s,l',dim',w,pw,chron,primitive,oneK,zero,reg,log,hit,hpw,roomK,_⟩ :=
    R.matched_signed_chart_with_sensitivity one l dim base sign signed room
  exact ⟨K,p,s,l',dim',w,pw,chron,primitive,oneK,zero,reg,log,hit,hpw,roomK⟩

#print axioms matched_signed_chart_with_sensitivity_and_rows
#print axioms matched_signed_chart_with_sensitivity

#print axioms Width.moderate_of_log
#print axioms Retention.Passive.last_coordinate
#print axioms matched_signed_chart

end FloorPlan
end Hilbert16.CleanRoom
