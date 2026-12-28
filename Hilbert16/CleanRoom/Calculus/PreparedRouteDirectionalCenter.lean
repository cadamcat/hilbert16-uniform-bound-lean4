import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterSlots
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterSum
import Hilbert16.CleanRoom.Calculus.PreparedRouteDerivativeCoordinate
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaState
import Hilbert16.CleanRoom.Calculus.PreparedRouteHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteHistoryExact
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.PreparedRouteStore
import Hilbert16.CleanRoom.Calculus.PreparedRouteStoredSlots
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RegularSlot
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The prepared directional center and its visible sum -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T Tag : Type} {m₀ n₀ k₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {b : Space n} {u : Space 1} {P : RealPacketField T F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {later : LaterWordsFamily} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core}

theorem center_sum_wellFormed (i : Fin (d + 1)) (z : Fin (n + 1)) (p l q : ℕ) :
    Stage.wellFormed Y B ((PacketFormula.base i).centerSum z p l q) := by
  induction q with
  | zero => trivial
  | succ q ih =>
    exact ⟨ih, admissible_pow _ (derivative_power_wellFormed i z q) _⟩

/-- At the selected last direction, store the positive even sum and its
regular center equation on one prepared product. The output retains the
exact root hits, both literal slot identities, and the leading germ.
Source: `04-calculus.tex:197–241,623–652`; `05-elimination.tex:710–748`. -/
theorem prepared_directional_center (H : PreparedChain later source free Y B) (through : H.Through)
    (shape : PreparedFormulaFormation (@later m (n + 1) k (Fin.append b u)) Y B)
    (i : Fin (d + 1)) (p l : ℕ) (high : 1 < p)
    (continuation : ∀ (read : (PreparedState.initial (A := B) H.ready.1).Reading
      (value Y ((PacketFormula.base i).centerSum (Fin.last n) p l (p - 1)))),
      (read.next.fields read.slot).Positive →
        PreparedFormulaFormation (@later m (n + 1) k (Fin.append b u)) read.stored read.storedMap.anchors)
    {g : Space (n + 1) → ℝ} (an : AnalyticAt ℝ g (Fin.append b u))
    (coeff : ∀ side, ((Y i).core.tree.array side).coeff 0 = realCoefficientGerm g an)
    (lower : iteratedFDeriv ℝ (p - 1) g (Fin.append b u) (fun _ => Pi.single (Fin.last n) 1) = 0)
    (top : iteratedFDeriv ℝ p g (Fin.append b u) (fun _ => Pi.single (Fin.last n) 1) ≠ 0)
    (zeros : ∀ a, (Y i).value (B.point a) = 0) :
    ∃ (Z : Fin (d + 1 + 1 + 1) → RealPacketField Tag F (n + 1) (Fin.append b u))
      (C : PacketRegimeWitness (Z 0).core) (J : PreparedChain later source free Z C),
      let scalar := i.castSucc.castSucc
      let sumSlot := (Fin.last (d + 1)).castSucc
      let equation := Fin.last (d + 1 + 1)
      J.Through ∧ Stage.Regular (q := 1) Z (fun _ => equation) ∧
        (∀ side, ((Z scalar).core.tree.array side).coeff 0 = realCoefficientGerm g an) ∧
        (∀ a, (Z scalar).value (C.point a) = 0) ∧
        (∀ x ∈ (Z 0).core.realDomain, (Z sumSlot).value x =
          value Z ((PacketFormula.base scalar).centerSum (Fin.last n) p l (p - 1)) x) ∧
        ∀ x ∈ (Z 0).core.realDomain, (Z equation).value x =
          ambientJet (List.replicate (p - 1) (Fin.castAdd k (Fin.last n))) (Z scalar).value x := by
  let z := Fin.last n
  let f : PacketFormula (d + 1) (n + 1) m k := (PacketFormula.base i).centerSum z p l (p - 1)
  obtain ⟨center, pos, _⟩ := shape.centerSum_read H.ready.1 i z p l (p - 1) (H.ready.2 i) an coeff
  have valid : Stage.wellFormed Y B f := center_sum_wellFormed i z p l (p - 1)
  let K := H.absorb H.ready.1 f valid center pos
  have hit : K.Through := H.through_absorb through H.ready.1 f valid center pos
  have kept (side : Bool) : ((center.stored i.castSucc).core.tree.array side).coeff 0 = realCoefficientGerm g an := by
    rw [center.stored_old_tree, coeff]
  have nextOrder : p - 1 + 1 = p := by omega
  have top' : iteratedFDeriv ℝ (p - 1 + 1) g (Fin.append b u) (fun _ => Pi.single z 1) ≠ 0 := by
    rw [nextOrder]
    exact top
  obtain ⟨derivative, positive, exactCoeff, _, centerZero, centerRegular⟩ :=
    (continuation center pos).derivative_coordinate K.ready.1 i.castSucc z (p - 1)
      (K.ready.2 i.castSucc) an kept lower top'
  let df : PacketFormula (d + 1 + 1) (n + 1) m k := (PacketFormula.deriv z)^[p - 1] (.base i.castSucc)
  have wf : Stage.wellFormed center.stored center.storedMap.anchors df :=
    derivative_power_wellFormed i.castSucc z (p - 1)
  let J := K.absorb K.ready.1 df wf derivative positive
  have exactAnchors : J.Through := K.through_absorb hit K.ready.1 df wf derivative positive
  let equation := Fin.last (d + 1 + 1)
  have coefficient (side : Bool) : ((derivative.stored equation).core.tree.array side).coeff 0 =
      realCoefficientGerm (ambientJet (List.replicate (p - 1) z) g)
        (analyticAt_ambientJet an (List.replicate (p - 1) z)) := by
    unfold equation
    rw [derivative.stored_last]
    exact exactCoeff side
  have regular := Stage.regular_slot derivative.stored equation
    (analyticAt_ambientJet an (List.replicate (p - 1) z)) coefficient centerZero centerRegular
  have finalCoeff (side : Bool) :
      ((derivative.stored i.castSucc.castSucc).core.tree.array side).coeff 0 = realCoefficientGerm g an := by
    rw [derivative.stored_old_tree, kept]
  have finalZeros (a : ℕ) : (derivative.stored i.castSucc.castSucc).value
      (derivative.storedMap.anchors.point a) = 0 := by
    have oldest := center.storedMap.exact_hit (derivative.storedMap.subsequence a)
    have middle := derivative.storedMap.exact_hit a
    change derivative.storedMap.anchors.point a =
      center.storedMap.anchors.point (derivative.storedMap.subsequence a) at middle
    change center.storedMap.anchors.point (derivative.storedMap.subsequence a) =
      B.point (center.storedMap.subsequence (derivative.storedMap.subsequence a)) at oldest
    rw [derivative.stored_old_value i.castSucc (derivative.storedMap.anchors.admissible a), middle,
      center.stored_old_value i (center.storedMap.anchors.admissible _), oldest]
    exact zeros _
  obtain ⟨sumEq, equationEq⟩ := center.stored_center_slots i z p l derivative
  exact ⟨derivative.stored, derivative.storedMap.anchors, J, exactAnchors, regular, finalCoeff,
    finalZeros, sumEq, equationEq⟩

#print axioms prepared_directional_center

end Hilbert16.CleanRoom.Route
