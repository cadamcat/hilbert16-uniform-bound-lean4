import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreeInputs
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LayoutSlots
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftOpenMonomials
import Hilbert16.CleanRoom.LiftOpenSelect
import Hilbert16.CleanRoom.LiftStart
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveChronology
import Hilbert16.CleanRoom.PromotionDirect
import Hilbert16.CleanRoom.PromotionOpening
import Hilbert16.CleanRoom.ReorderNear
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseRead
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionAnchors
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.ThicknessResponse
import Hilbert16.Retest.PrefixSupport
/-! # The common inputs of a promoted chart

The designated residual is an exogenous input of the center chart.
Its ambient position is therefore outside the retained positions.
The solve of the signed equation erases just the transverse slot.
All the independent center inputs keep their old positions.
Source: `05-elimination.tex:103–117,233–281,319–332,354–372`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m₀ n₀ k₀ e r : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} (R : LiftRequest X I L)

private theorem erased_ordinary {n k : ℕ} (x : Space ((n + 1) + k)) (i : Fin n) :
    eraseGraphState (q := 1) x (Fin.castAdd k i) = x (Fin.castAdd k (Fin.castAdd 1 i)) := by
  rw [eraseGraphState, Fin.append_left]

private theorem erased_free {n k : ℕ} (x : Space ((n + 1) + k)) (i : Fin k) :
    eraseGraphState (q := 1) x (Fin.natAdd n i) = x (Fin.natAdd (n + 1) i) := by
  rw [eraseGraphState, Fin.append_right]

set_option maxHeartbeats 2000000 in
theorem lift_open_promotion (calculus : Packages.FormulaPacketClosure source)
    {d n : ℕ} {b : Space n} {q : Promotion n I.m I.k} {ξ : Fin e}
    (mode : R.mode = .promotion d b q ξ) (depth : ℕ) {cnt : ℕ} (γ : Fin cnt → Space I.m)
    (nonneg : ∀ gi, 0 ≤ exponentOfCoordinates I.m (γ gi)) :
    ∃ (TW : Type) (mW kW nW dW : ℕ) (FW : FlagSignature mW kW) (bW : Space nW)
      (YW : Fin (dW + 1) → RealPacketField TW FW nW bW) (BW : PacketRegimeWitness (YW 0).core)
      (HW : StageHistory source YW BW) (V : Segment X I HW.endpoint) (time : ℕ → ℕ)
      (extra : List (Change I.m I.k)) (p : CommonInputs J HW.endpoint R.mode.fresh)
      (proj : CommonInputs J I 1),
      V.retention = R.retention ∧ V.clock = R.clock ∧ R.mode.reorder [] ∧ V.StoredStart ∧
      extra.length = cnt + I.n ∧
      (∀ c ∈ extra, c.Auxiliary) ∧
      V.changes = reverseBlock J.n (I.d + 1) I.m I.k depth ++ extra ++ [.select] ++
        [R.mode.withStored (I.d + 1 + (cnt + I.n))] ∧
      (∀ j c, V.changes[j]? = some c → V.validChange j c) ∧
      StrictMono time ∧ (∀ a, I.indexAt HW.endpoint V.earlier a = R.referenceIndex (time a)) ∧
      p.retains ∧ (∀ i, (proj.ordinary i).val = i.val) ∧
      (∀ x, proj.project (I.inputAt HW.endpoint V.earlier x) = p.project x) ∧
      (∃ w : Fin I.n, w.val = J.n ∧ V.earlier.ReverseList w depth γ) ∧
      (∀ x ∈ HW.endpoint.field.core.realDomain, V.atStart x R.augmented.transverseIndex =
        R.widthPower (V.atStart x) * lateralSign q.sign) ∧
      ∀ᶠ a in atTop, p.project (HW.endpoint.anchors.point a) =
        J.anchors.point (J.indexAt D C.earlier (time a)) := by
  have spec := R.prescribed
  rw [mode, Transverse.matchesWidth] at spec
  obtain ⟨hd, hn, hbI, hw⟩ := spec
  have hJ : J.n = n := (Nat.succ.inj (hn.trans R.augmented.1)).symm
  have hk := R.augmented.2.1
  obtain ⟨j, z, hj, hz, chain, test⟩ := R.sensitivity _ _ _ q ξ mode
  have equal : R.ambientSlot (L.exogenous ξ) = j := by
    apply InputPlace.ofIndex_injective
    rw [R.place_ambientSlot, InputPlace.ofIndex_direct hn hj]
    exact InputPlace.ofIndex_residual hJ.symm hk (R.promotion_slot _ _ _ q ξ mode)
  have unused : j ∉ range R.retention.position :=
    (R.liftSlots_added j).mp (.inr ⟨ξ, equal⟩)
  have nofresh : R.mode.fresh = 0 := by rw [mode]; rfl
  have power : R.mode.power = 1 := by rw [mode]; rfl
  have reorder : R.mode.reorder [] := by rw [mode]; rfl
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
  have hwe : R.width = q.width := eq_of_heq hw
  obtain rfl : j = q.directSlot := eq_of_heq hj
  obtain rfl : z = Fin.castAdd kI (Fin.last n) := eq_of_heq hz
  have reg := R.regular
  rw [hwe] at reg chain test
  obtain ⟨TW, dW, YW, BW, HW, V, extra, time, ret, clk, changes, len, stores, stored, valid,
    strict, idx, rev, erase, equation, carried⟩ :=
    HI.opening_promotion calculus R.startSegment rfl depth q reg unused chain test
      R.referenceIndex hpick γ nonneg
  let p : CommonInputs J HW.endpoint R.mode.fresh :=
    { ordinary := ⟨Fin.cast hJ, fun _ _ e => by
        have eq := congrArg Fin.val e
        exact Fin.ext eq⟩
      count := by show n = J.n + R.mode.fresh; omega
      base := fun i => by
        show b (Fin.cast hJ i) = J.b i
        rw [hb0, hJb']
      free := hk }
  let proj : CommonInputs J HI.endpoint 1 :=
    { ordinary := ⟨fun i => (Fin.cast hJ i).castSucc, fun _ _ e => by
        have eq := congrArg Fin.val e
        exact Fin.ext eq⟩
      count := by show n + 1 = J.n + 1; omega
      base := fun i => by
        show (Fin.append b (0 : Space 1) : Space (n + 1)) (Fin.castAdd 1 (Fin.cast hJ i)) = J.b i
        rw [Fin.append_left, hb0, hJb']
      free := hk }
  refine ⟨_, _, _, _, _, _, _, _, _, HW, V, time, extra, p, proj, ret, clk, reorder, stored,
    len, stores, ?_, valid, strict, idx, ?_, fun _ => rfl, ?_, ⟨Fin.last n, hJ.symm, rev⟩, ?_, ?_⟩
  · rw [changes, mode, hJ, List.append_assoc _ [Change.select]]
    rfl
  · intro i
    exact ((congrArg (· + i.val) nofresh).trans (Nat.zero_add _)).symm
  · intro x
    funext l
    induction l using Fin.addCases with
    | left i =>
      simp only [CommonInputs.project, Fin.append_left]
      have h : eraseGraphState (n := n) (k := kI) (q := 1) (V.atStart x)
          (Fin.castAdd kI (Fin.cast hJ i)) = x (Fin.castAdd kI (Fin.cast hJ i)) :=
        congrFun (erase x) _
      exact (erased_ordinary (n := n) (k := kI) (V.atStart x) (Fin.cast hJ i)).symm.trans h
    | right i =>
      simp only [CommonInputs.project, Fin.append_right]
      have h : eraseGraphState (n := n) (k := kI) (q := 1) (V.atStart x)
          (Fin.natAdd n (Fin.cast hk.symm i)) = x (Fin.natAdd n (Fin.cast hk.symm i)) :=
        congrFun (erase x) _
      exact (erased_free (n := n) (k := kI) (V.atStart x) (Fin.cast hk.symm i)).symm.trans h
  · intro x hx
    have last : R.augmented.transverseIndex = Fin.castAdd kI (Fin.last n) := Fin.ext hJ
    rw [last, widthPower, power, pow_one, hwe]
    exact equation x hx
  · filter_upwards [carried] with a ha
    change p.project (BW.point a) = _
    rw [ha]
    funext l
    induction l using Fin.addCases with
    | left i =>
      simp only [CommonInputs.project, Fin.append_left]
      change eraseGraphState (q := 1) (BI.point (R.referenceIndex (time a)))
        (Fin.castAdd kI (Fin.cast hJ i)) = _
      rw [eraseGraphState, Fin.append_left]
      exact Endpoint.restrict_anchors R.augmented.2.2.2.1 R.augmented.2.2.2.2
        (J.indexAt D C.earlier (time a)) (Fin.castAdd kI (Fin.castAdd 1 (Fin.cast hJ i)))
        (Fin.castAdd J.k i) (Or.inl ⟨i.isLt, rfl⟩)
    | right i =>
      simp only [CommonInputs.project, Fin.append_right]
      change eraseGraphState (q := 1) (BI.point (R.referenceIndex (time a)))
        (Fin.natAdd n (Fin.cast hk.symm i)) = _
      rw [eraseGraphState, Fin.append_right]
      exact Endpoint.restrict_anchors R.augmented.2.2.2.1 R.augmented.2.2.2.2
        (J.indexAt D C.earlier (time a)) (Fin.natAdd (n + 1) (Fin.cast hk.symm i))
        (Fin.natAdd J.n i) (Or.inr ⟨by show J.n < n + 1 + i.val; omega,
          by show J.n + i.val + 1 = n + 1 + i.val; omega⟩)

#print axioms lift_open_promotion

end Hilbert16.CleanRoom.LiftRequest
