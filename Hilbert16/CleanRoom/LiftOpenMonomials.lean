import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftOpenSelect
import Hilbert16.CleanRoom.LiftStart
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OpeningMonomials
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReorderNear
import Hilbert16.CleanRoom.ReorderStep
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseRead
import Hilbert16.CleanRoom.ReverseWidth
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionAnchors
import Hilbert16.CleanRoom.SectionScale
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.Retest.PrefixSupport
/-! # The opening of a lifted request with stored monomial corrections

Store the reverse Taylor polynomials of all base slots and the
finite list of nonnegative-order monomials. The actual locations
of the stored polynomials, the transverse equation and the common
input maps survive the first substitution and reorder.
Source: `05-elimination.tex:233–302,319–332,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- The reorder moves the new ordinary value to the first position. -/
theorem reorder_input_fresh {n k : ℕ} (b : Space n) (u : Space 1)
    (x : Space ((n + 1) + k)) :
    affinePacketInput k (Fin.append b u) (Fin.cons (u 0) b : Space (n + 1))
      (rotateFirst n) x (Fin.castAdd k (Fin.last n)) = x (Fin.castAdd k 0) := by
  rw [affinePacketInput_ordinary]
  show (Fin.append b u - rotateFirst n (Fin.cons (u 0) b : Space (n + 1)) +
      rotateFirst n (fun i => x (Fin.castAdd k i))) (Fin.last n) = _
  rw [Pi.add_apply, Pi.sub_apply, rotateFirst_last, rotateFirst_last, Fin.cons_zero,
    show (Fin.last n : Fin (n + 1)) = Fin.natAdd n (0 : Fin 1) from rfl, Fin.append_right]
  simp

namespace LiftRequest

variable {X I Y J D : Endpoint source} {e r : ℕ} {C : Segment Y J D} {L : Layout C e r}
  (R : LiftRequest X I L)

theorem lift_open_selected_monomials (calculus : Packages.FormulaPacketClosure source)
    {d n : ℕ} {b : Space n} {u : Space 1} {t : ThicknessFloor d n I.m I.k}
    (mode : R.mode = .thickness b u t) (depth : ℕ) {cnt : ℕ} (γ : Fin cnt → Space I.m)
    (nonneg : ∀ gi, 0 ≤ exponentOfCoordinates I.m (γ gi)) :
    ∃ (TW : Type) (mW kW nW dW : ℕ) (FW : FlagSignature mW kW) (bW : Space nW)
      (YW : Fin (dW + 1) → RealPacketField TW FW nW bW) (BW : PacketRegimeWitness (YW 0).core)
      (HW : StageHistory source YW BW) (V : Segment X I HW.endpoint) (time : ℕ → ℕ) (perm : List (Change I.m I.k))
      (p : CommonInputs J HW.endpoint 1) (proj : CommonInputs J I 1),
      V.retention = R.retention ∧ V.clock = R.clock ∧ R.mode.reorder perm ∧ V.StoredStart ∧
      (∃ extra : List (Change I.m I.k), extra.length = cnt + I.n ∧
        (∀ c ∈ extra, c.Auxiliary) ∧
        V.changes = reverseBlock J.n (I.d + 1) I.m I.k depth ++ extra ++ [.select] ++
          R.mode.withStored (I.d + 1 + (cnt + I.n)) :: perm) ∧
      (∀ (j : ℕ) (c : Change I.m I.k), V.changes[j]? = some c → V.validChange j c) ∧
      StrictMono time ∧ (∀ a, I.indexAt HW.endpoint V.earlier a = R.referenceIndex (time a)) ∧
      p.retains ∧ (∀ i, (proj.ordinary i).val = i.val) ∧
      (∀ x, proj.project (I.inputAt HW.endpoint V.earlier x) = p.project x) ∧
      (∃ (w : Fin I.n) (fresh : Fin HW.endpoint.n), w.val = J.n ∧ fresh.val = 0 ∧
        V.earlier.ReverseList w depth γ ∧
        (∀ x ∈ HW.endpoint.field.core.realDomain,
          I.inputAt HW.endpoint V.earlier x (Fin.castAdd I.k w) =
            I.history.value R.width.formula (I.inputAt HW.endpoint V.earlier x) ^ t.power *
              x (Fin.castAdd HW.endpoint.k fresh)) ∧
        ∀ᶠ i in atTop, HW.endpoint.anchors.point i (Fin.castAdd HW.endpoint.k fresh) = u 0) ∧
      ∀ᶠ a in atTop, p.project (HW.endpoint.anchors.point a) = J.anchors.point (J.indexAt D C.earlier (time a)) := by
  have prescribed := R.prescribed
  rw [mode] at prescribed
  obtain ⟨hd, hn, hbI, hw⟩ := prescribed
  have hstored : R.mode.withStored (I.d + 1 + (cnt + I.n)) =
      Transverse.withStored (I.d + 1 + (cnt + I.n)) (Transverse.thickness b u t : Transverse I.m I.k e) := by
    rw [mode]
  have hperm : R.mode.reorder [.affine (Fin.append b u) (Fin.cons (u 0) b : Space (n + 1))
      (rotateFirst n)] := by
    rw [mode]
    exact ⟨rotateFirst n, rotateFirst_castSucc n, rotateFirst_last n, rfl⟩
  have hJ : J.n = n := by
    have := R.augmented.1
    omega
  have hk : I.k = J.k := R.augmented.2.1
  have hpick := R.referenceIndex_strictMono
  obtain ⟨hIb, hJb⟩ := Endpoint.restrict_base R.augmented.2.2.2.1 R.augmented.2.2.2.2
  have hJb' : ∀ i, J.b i = 0 := fun i => (Fin.heq_fun_iff rfl).mp hJb i
  subst hd
  rcases I with ⟨TagI, mI, kI, nI, dI, FI, bI, YI, BI, HI⟩
  subst hn
  obtain rfl : bI = Fin.append b (0 : Space 1) := eq_of_heq hbI
  have hb0 : ∀ i, b i = 0 := by
    intro i
    have := (Fin.heq_fun_iff (by show n + 1 = J.n + 1; omega)).mp hIb (Fin.castAdd 1 i)
    simpa [Fin.append_left] using this
  have hwe : R.width = t.width := eq_of_heq hw
  -- the opening at the reference indices
  obtain ⟨Tag', D', Y', B', H', h, ⟨τ, hτ, hidx⟩, lowerI, freeI, carried, reverseSlots, equation, fresh,
    ⟨Vo, extra, hret, hclock, hvalid, hlen, hstoreE, hch, storedStart⟩⟩ :=
    HI.opening_selected_monomials calculus R.startSegment rfl (fun j c hc => by cases hc) depth R.width
      R.regular t.power t.positive u R.referenceIndex hpick γ nonneg
  -- the reorder of the fresh input
  obtain ⟨Y'', B'', H'', S, -, -, hS, idxS, inpS, keptS, _, _⟩ := H'.reorder_near calculus
  have indexW : ∀ a, HI.endpoint.indexAt H''.endpoint (Vo.extend S).earlier a =
      R.referenceIndex (τ a) := by
    intro a
    have e := congrFun (Endpoint.indexAt_trans h S.earlier) a
    rw [idxS] at e
    exact e.trans (hidx a)
  have inputW : ∀ x, HI.endpoint.inputAt H''.endpoint (Vo.extend S).earlier x =
      HI.endpoint.inputAt H'.endpoint h (affinePacketInput kI (Fin.append b u)
        (Fin.cons (u 0) b : Space (n + 1)) (rotateFirst n) x) := by
    intro x
    have e := congrFun (Endpoint.inputAt_trans h S.earlier) x
    rw [inpS] at e
    exact e
  -- the common inputs with the center
  obtain ⟨p, hp⟩ : ∃ p : CommonInputs J H''.endpoint 1, ∀ i, (p.ordinary i).val = i.val + 1 :=
    ⟨{ ordinary := ⟨fun i => (Fin.cast hJ i).succ, fun i i' e => Fin.ext (by
          have := congrArg Fin.val e
          simp only [Fin.val_succ, Fin.val_cast] at this
          omega)⟩
       count := by show n + 1 = J.n + 1; omega
       base := fun i => by
         show (Fin.cons (u 0) b : Space (n + 1)) (Fin.cast hJ i).succ = J.b i
         rw [Fin.cons_succ, hb0, hJb']
       free := hk }, fun i => rfl⟩
  obtain ⟨proj, hproj⟩ : ∃ proj : CommonInputs J HI.endpoint 1,
      ∀ i, (proj.ordinary i).val = i.val :=
    ⟨{ ordinary := ⟨fun i => (Fin.cast hJ i).castSucc, fun i i' e => Fin.ext (by
          have := congrArg Fin.val e
          simp only [Fin.val_castSucc, Fin.val_cast] at this
          omega)⟩
       count := by show n + 1 = J.n + 1; omega
       base := fun i => by
         show (Fin.append b (0 : Space 1) : Space (n + 1)) (Fin.cast hJ i).castSucc = J.b i
         rw [show ((Fin.cast hJ i).castSucc : Fin (n + 1)) = Fin.castAdd 1 (Fin.cast hJ i) from rfl,
           Fin.append_left, hb0, hJb']
       free := hk }, fun i => rfl⟩
  have inputs : ∀ x, proj.project (HI.endpoint.inputAt H''.endpoint (Vo.extend S).earlier x) =
      p.project x := by
    intro x
    funext l
    induction l using Fin.addCases with
    | left j =>
      simp only [CommonInputs.project, Fin.append_left]
      have hj : proj.ordinary j = Fin.castAdd 1 (Fin.cast hJ j) := Fin.ext (by simp [hproj])
      have hj' : p.ordinary j = (Fin.cast hJ j).succ := Fin.ext (by simp [hp])
      rw [hj, hj', inputW]
      exact (lowerI _ _).trans (reorder_input_lower b u x _)
    | right j =>
      simp only [CommonInputs.project, Fin.append_right]
      rw [inputW]
      exact (freeI _ _).trans (affinePacketInput_free _ _ _ _ _)
  -- the anchors of the new chart project to the center anchors
  have anchorsW : ∀ᶠ a in atTop, p.project (H''.endpoint.anchors.point a) =
      J.anchors.point (J.indexAt D C.earlier (τ a)) := by
    filter_upwards [carried, keptS] with a hc hk
    have hk' : affinePacketInput kI (Fin.append b u) (Fin.cons (u 0) b : Space (n + 1))
        (rotateFirst n) (H''.endpoint.anchors.point a) = H'.endpoint.anchors.point a :=
      (congrFun inpS _).symm.trans (hk.trans (congrArg H'.endpoint.anchors.point (congrFun idxS a)))
    funext l
    induction l using Fin.addCases with
    | left j =>
      simp only [CommonInputs.project, Fin.append_left]
      have hj' : p.ordinary j = (Fin.cast hJ j).succ := Fin.ext (by simp [hp])
      rw [hj']
      have e1 : H''.endpoint.anchors.point a (Fin.castAdd kI (Fin.cast hJ j).succ) =
          H'.endpoint.anchors.point a (Fin.castAdd kI (Fin.castAdd 1 (Fin.cast hJ j))) :=
        (reorder_input_lower b u _ _).symm.trans (congrFun hk' _)
      have e2 := hc.1 (Fin.cast hJ j)
      have e3 := congrArg (fun t => BI.point t (Fin.castAdd kI (Fin.castAdd 1 (Fin.cast hJ j))))
        (hidx a)
      have e4 := Endpoint.restrict_anchors R.augmented.2.2.2.1 R.augmented.2.2.2.2
        (J.indexAt D C.earlier (τ a)) (Fin.castAdd kI (Fin.castAdd 1 (Fin.cast hJ j)))
        (Fin.castAdd J.k j) (Or.inl ⟨by simp only [Fin.val_castAdd, Fin.val_cast]; exact j.isLt,
          by simp only [Fin.val_castAdd, Fin.val_cast]⟩)
      exact e1.trans (e2.trans (e3.trans e4))
    | right j =>
      simp only [CommonInputs.project, Fin.append_right]
      have f1 : H''.endpoint.anchors.point a (Fin.natAdd (n + 1) (Fin.cast p.free.symm j)) =
          H'.endpoint.anchors.point a (Fin.natAdd (n + 1) (Fin.cast p.free.symm j)) :=
        (affinePacketInput_free (Fin.append b u) (Fin.cons (u 0) b : Space (n + 1)) (rotateFirst n)
          (H''.endpoint.anchors.point a) (Fin.cast p.free.symm j)).symm.trans (congrFun hk' _)
      have f2 := hc.2 (Fin.cast p.free.symm j)
      have f3 := congrArg (fun t => BI.point t (Fin.natAdd (n + 1) (Fin.cast p.free.symm j)))
        (hidx a)
      have f4 := Endpoint.restrict_anchors R.augmented.2.2.2.1 R.augmented.2.2.2.2
        (J.indexAt D C.earlier (τ a)) (Fin.natAdd (n + 1) (Fin.cast p.free.symm j))
        (Fin.natAdd J.n j) (Or.inr ⟨by show J.n < n + 1 + j.val; omega,
          by show J.n + j.val + 1 = n + 1 + j.val; omega⟩)
      exact f1.trans (f2.trans (f3.trans f4))
  refine ⟨_, _, _, _, _, _, _, _, _, H'', Vo.extend S, τ, _, p, proj, hret, hclock, hperm, storedStart.extend S,
    ⟨extra, hlen, hstoreE, ?_⟩,
    ?_, hτ, indexW,
    fun i => by rw [hp]; omega, hproj, inputs,
    ⟨Fin.last n, (0 : Fin (n + 1)), hJ.symm, rfl, reverseSlots.extend S.earlier, ?_, ?_⟩,
    anchorsW⟩
  · have step := Segment.extend_changes Vo S
    rw [hch, hS] at step
    refine step.trans ?_
    rw [hstored, hJ, hwe]
    dsimp only [StageHistory.endpoint]
    simp only [startSegment, List.map_cons, List.map_nil]
    have shape : ∀ (l₁ l₂ : List (Change mI kI)) (a b c : Change mI kI),
        [] ++ l₁ ++ l₂ ++ [a, b] ++ [c] = l₁ ++ l₂ ++ [a] ++ [b, c] := by
      intros
      simp
    exact shape _ _ _ _ _
  · refine Segment.extend_valid Vo S hvalid fun j c hc => ?_
    rw [hS] at hc
    rcases j with _ | j
    · cases Option.some.inj hc
      trivial
    · simp at hc

  · intro x hx
    have read := equation _ (S.earlier.inside x hx)
    have last : H'.endpoint.inputAt H''.endpoint S.earlier x (Fin.castAdd kI (Fin.last n)) =
        x (Fin.castAdd kI (0 : Fin (n + 1))) :=
      (congrFun (congrFun inpS x) _).trans (reorder_input_fresh b u x)
    have eq := congrFun (Endpoint.inputAt_trans h S.earlier) x
    rw [last] at read
    erw [eq]
    exact read
  · filter_upwards [keptS, fresh] with a ha hu
    have eq : affinePacketInput kI (Fin.append b u) (Fin.cons (u 0) b : Space (n + 1))
        (rotateFirst n) (H''.endpoint.anchors.point a) = H'.endpoint.anchors.point a :=
      (congrFun inpS _).symm.trans (ha.trans (congrArg H'.endpoint.anchors.point (congrFun idxS a)))
    exact (reorder_input_fresh b u (H''.endpoint.anchors.point a)).symm.trans
      ((congrFun eq _).trans hu)

end LiftRequest

#print axioms LiftRequest.lift_open_selected_monomials

end Hilbert16.CleanRoom
