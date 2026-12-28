import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LayoutSlots
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.AdmittedRegularCut
import Hilbert16.CleanRoom.Tools.RestrictionAddedTrace
/-! # The references of a chart read through its zero section

A zero section removes the last ordinary input of a chart. Every input of
the section is an input of the chart at the same place, the free inputs
after the one removed ordinary input. The added inputs of a passive block
of the section are thus the added inputs of the corresponding block of
the chart, and the inputs of a lower call on the section are lifted to the
ambient chart at the positions of the corresponding inputs of the chart.
Source: `05-elimination.tex:84–98,233–249,383–400,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The inputs of a section placed among the inputs of the chart: the
ordinary inputs keep their place, the free inputs move past the removed
last ordinary input. -/
def sectionLift {I W : Endpoint source} (hn : I.n + 1 = W.n) (hk : I.k = W.k) :
    Fin (I.n + I.k) ↪ Fin (W.n + W.k) :=
  ⟨fun r => ⟨if r.val < I.n then r.val else r.val + 1,by have := r.isLt; split_ifs <;> omega⟩,by
    intro a c h
    simp only [Fin.mk.injEq] at h
    apply Fin.ext
    split_ifs at h <;> omega⟩

theorem sectionLift_val {I W : Endpoint source} (hn : I.n + 1 = W.n) (hk : I.k = W.k) (r : Fin (I.n + I.k)) :
    (sectionLift hn hk r).val = if r.val < I.n then r.val else r.val + 1 := rfl

namespace Retention

variable {E D : Endpoint source}

/-- An ordinary place of a passive comparison is retained exactly after its
passive block. -/
theorem Passive.mem_position_ordinary {p : Retention E D} (hp : p.Passive) (j : Fin (D.n + D.k))
    (hj : j.val < D.n) : j ∈ range p.position ↔ D.n - E.n ≤ j.val := by
  let j' : Fin D.n := ⟨j.val,hj⟩
  have e : j = Fin.castAdd D.k j' := Fin.ext rfl
  have key := (position_ordinary_not_range (p := p) j').trans (hp.ordinary_not_range j')
  rw [e]
  constructor
  · intro hm
    by_contra lt
    exact key.mpr (by change j.val < D.n - E.n; omega) hm
  · intro ge
    have ge' : D.n - E.n ≤ j.val := ge
    by_contra hm
    have := key.mp hm
    change j.val < D.n - E.n at this
    omega

/-- A free place is retained exactly when its free input is. -/
theorem mem_position_free (p : Retention E D) (j : Fin (D.n + D.k)) (hj : D.n ≤ j.val) :
    j ∈ range p.position ↔ (⟨j.val - D.n,by have := j.isLt; omega⟩ : Fin D.k) ∈ range p.free := by
  have e : j = Fin.natAdd D.n (⟨j.val - D.n,by have := j.isLt; omega⟩ : Fin D.k) :=
    Fin.ext (by simp only [Fin.val_natAdd]; omega)
  have key := position_free_not_range (p := p) (⟨j.val - D.n,by have := j.isLt; omega⟩ : Fin D.k)
  rw [← e] at key
  exact not_iff_not.mp key

/-- The value of an ordinary place read through a comparison. -/
theorem position_val_ordinary (p : Retention E D) (j : Fin (E.n + E.k)) (hj : j.val < E.n) :
    (p.position j).val = (p.ordinary ⟨j.val,hj⟩).val := by
  have h : ∀ j' : Fin E.n, (p.position (Fin.castAdd E.k j')).val = (p.ordinary j').val := fun j' => by
    simp [position]
  have := h ⟨j.val,hj⟩
  rwa [show Fin.castAdd E.k (⟨j.val,hj⟩ : Fin E.n) = j from Fin.ext rfl] at this

/-- The value of a free place read through a comparison. -/
theorem position_val_free (p : Retention E D) (j : Fin (E.n + E.k)) (hj : E.n ≤ j.val) :
    (p.position j).val = D.n + (p.free ⟨j.val - E.n,by have := j.isLt; omega⟩).val := by
  have h : ∀ f : Fin E.k, (p.position (Fin.natAdd E.n f)).val = D.n + (p.free f).val := fun f => by
    simp [position]
  have := h ⟨j.val - E.n,by have := j.isLt; omega⟩
  rwa [show Fin.natAdd E.n (⟨j.val - E.n,by have := j.isLt; omega⟩ : Fin E.k) = j from
    Fin.ext (by simp only [Fin.val_natAdd]; omega)] at this

end Retention

/-- The added inputs of a passive block of the section are placed at the
added inputs of a passive block of the chart with the same added ordinary
count and the same retained free inputs. -/
theorem References.sectionLift {S I V X W W' : Endpoint source} {B : Segment S I V} {Q : Segment X W W'}
    {r : ℕ} {refs : Fin r ↪ Fin (I.n + I.k)} (h : References B refs)
    (hB : B.retention.Passive) (hQ : Q.retention.Passive) (hn : I.n + 1 = W.n) (hk : I.k = W.k)
    (count : I.n - S.n = W.n - X.n) (pos : 0 < X.n) (le : X.n ≤ W.n) (leB : S.n ≤ I.n)
    (freeRange : ∀ f : Fin I.k, f ∈ range B.retention.free ↔ Fin.cast hk f ∈ range Q.retention.free) :
    References Q (refs.trans (Hilbert16.CleanRoom.sectionLift hn hk)) := by
  intro j
  constructor
  · rintro ⟨a,rfl⟩
    have hy := (h (refs a)).mp ⟨a,rfl⟩
    change Hilbert16.CleanRoom.sectionLift hn hk (refs a) ∉ range Q.retention.position
    by_cases small : (refs a).val < I.n
    · have lt : (Hilbert16.CleanRoom.sectionLift hn hk (refs a)).val < W.n := by
        rw [sectionLift_val,if_pos small]; omega
      rw [hQ.mem_position_ordinary _ lt,sectionLift_val,if_pos small]
      rw [hB.mem_position_ordinary _ small] at hy
      omega
    · have ge : W.n ≤ (Hilbert16.CleanRoom.sectionLift hn hk (refs a)).val := by
        rw [sectionLift_val,if_neg small]; omega
      rw [Q.retention.mem_position_free _ ge]
      rw [B.retention.mem_position_free _ (by omega),freeRange] at hy
      convert hy using 3
      simp only [Fin.coe_cast,sectionLift_val,if_neg small]
      omega
  · intro hj
    by_cases small : j.val < W.n
    · have lt : j.val < W.n - X.n := by
        by_contra no
        exact hj ((hQ.mem_position_ordinary j small).mpr (by omega))
      let y : Fin (I.n + I.k) := ⟨j.val,by omega⟩
      have hy : y ∉ range B.retention.position := by
        rw [hB.mem_position_ordinary y (by change j.val < I.n; omega)]
        change ¬ (I.n - S.n ≤ j.val)
        omega
      obtain ⟨a,ha⟩ := (h y).mpr hy
      refine ⟨a,?_⟩
      apply Fin.ext
      change (Hilbert16.CleanRoom.sectionLift hn hk (refs a)).val = j.val
      rw [ha,sectionLift_val,if_pos (by change j.val < I.n; omega)]
    · have big := j.isLt
      let y : Fin (I.n + I.k) := ⟨j.val - 1,by omega⟩
      have hy : y ∉ range B.retention.position := by
        rw [B.retention.mem_position_free y (by change I.n ≤ j.val - 1; omega),freeRange]
        rw [Q.retention.mem_position_free j (by omega)] at hj
        convert hj using 3
        simp only [Fin.coe_cast]
        change j.val - 1 - I.n = j.val - W.n
        omega
      obtain ⟨a,ha⟩ := (h y).mpr hy
      refine ⟨a,?_⟩
      apply Fin.ext
      change (Hilbert16.CleanRoom.sectionLift hn hk (refs a)).val = j.val
      rw [ha,sectionLift_val,if_neg (by change ¬ (j.val - 1 < I.n); omega)]
      change j.val - 1 + 1 = j.val
      omega

namespace LiftRequest

variable {e r : ℕ} {X I Y J D : Endpoint source} {C : Segment Y J D} {L : Layout C e r}

/-- A lower input read through the comparison of the section is lifted to
the ambient chart at the place of the corresponding input of the chart
read through a comparison with the same insertions. -/
theorem ambientSlot_position (R : LiftRequest X I L) {S W J' : Endpoint source}
    (q : Retention S J) (p : Retention W J') (hq : q.Passive) (hp : p.Passive)
    (hn : S.n + 1 = W.n) (hk : S.k = W.k) (dimJ : J'.n = I.n) (kJ : J'.k = I.k)
    (free : HEq q.free p.free) (x : Fin (S.n + S.k)) :
    R.ambientSlot (q.position x) =
      Fin.cast (congrArg₂ Nat.add dimJ kJ) (p.position (Hilbert16.CleanRoom.sectionLift hn hk x)) := by
  have cutN := R.augmented.1
  have cutK := R.augmented.2.1
  have leS : S.n ≤ J.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding q.ordinary
  apply Fin.ext
  rw [Fin.coe_cast]
  induction x using Fin.addCases with
  | left o =>
    have lt : (Hilbert16.CleanRoom.sectionLift hn hk (Fin.castAdd S.k o)).val < W.n := by
      rw [sectionLift_val,if_pos (by simp)]; simp; omega
    rw [Retention.position_val_ordinary p _ lt]
    simp only [Retention.position,Fin.addCases_left,ambientSlot,Fin.coe_castAdd,Fin.coe_cast,
      Fin.coe_castSucc]
    rw [hq.1,hp.1]
    simp only [sectionLift_val,Fin.coe_castAdd,if_pos o.isLt]
    omega
  | right f =>
    have ge : W.n ≤ (Hilbert16.CleanRoom.sectionLift hn hk (Fin.natAdd S.n f)).val := by
      rw [sectionLift_val,if_neg (by simp)]; simp; omega
    rw [Retention.position_val_free p _ ge]
    simp only [Retention.position,Fin.addCases_right,ambientSlot,Fin.val_natAdd,Fin.coe_cast]
    have read := heq_embedding_val hk (cutK.symm.trans kJ.symm) free
      (⟨(Hilbert16.CleanRoom.sectionLift hn hk (Fin.natAdd S.n f)).val - W.n,by
        have := (Hilbert16.CleanRoom.sectionLift hn hk (Fin.natAdd S.n f)).isLt; omega⟩ : Fin W.k)
    rw [read]
    have same : (Fin.cast hk.symm (⟨(Hilbert16.CleanRoom.sectionLift hn hk (Fin.natAdd S.n f)).val - W.n,by
        have := (Hilbert16.CleanRoom.sectionLift hn hk (Fin.natAdd S.n f)).isLt; omega⟩ : Fin W.k)) = f := by
      apply Fin.ext
      simp only [Fin.coe_cast,sectionLift_val,Fin.val_natAdd]
      rw [if_neg (by omega)]
      omega
    rw [same]
    omega

end LiftRequest

#print axioms sectionLift
#print axioms Retention.Passive.mem_position_ordinary
#print axioms Retention.mem_position_free
#print axioms Retention.position_val_ordinary
#print axioms Retention.position_val_free
#print axioms References.sectionLift
#print axioms LiftRequest.ambientSlot_position

end Hilbert16.CleanRoom
