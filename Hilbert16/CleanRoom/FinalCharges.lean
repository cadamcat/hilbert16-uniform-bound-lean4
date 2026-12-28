import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.CenterCharge
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CorrectedInputs
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FinalSelection
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.InteriorPowers
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PowerMovePrefix
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.ReciprocalGrowth
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StableSlice
/-! # The two power bounds at the final selected hit

The comparison balls before correction control a monomial
and its reciprocal separately. The selected point stays on
the retained free slice inside both balls. Taking the two
bounds there gives the charge at the completed hit, even
when no inverse estimate is requested.
Source: `05-elimination.tex:69–82,283–306,383–400,419–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace LiftRequest

variable {T : Type} {m n k e r pw B : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E O Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {W : Segment X I Z} {ν : Space J.m}

theorem finalSelection.lower (sel : R.finalSelection V W O R.ambientReferenceTransverse pw)
    (start : O.Earlier E) (tail : E.Earlier Z)
    (powers : R.interiorPowers V.earlier V.sameFree pw)
    (same : J.m = I.m)
    (mod : Factors.moderate ν (fun i => J.field.scale (R.hit i)) R.referenceTransverse)
    (low : ∀ᶠ i in atTop, R.referenceTransverse i ^ B ≤ monomialValue J.field ν (R.hit i)) :
    ∀ᶠ i in atTop, W.hitScale R.ambientReferenceTransverse i ^ (B + 2) ≤
      monomialValue I.field (ν ∘ Fin.cast same.symm) (W.atStart (Z.anchors.point i)) := by
  obtain ⟨_, ordered, hk, stable⟩ := sel
  have move := stable start tail (hk.symm.trans V.sameFree)
  simp only [Fin.cast_cast, ordered.1] at move
  obtain ⟨c, hc, bound⟩ := powers.2 same ν B mod low
  have clock : W.hitScale R.ambientReferenceTransverse =
      (R.ambientReferenceTransverse ∘ I.indexAt E V.earlier) ∘ E.indexAt Z tail := by
    rw [Segment.hitScale, Endpoint.indexAt_trans V.earlier tail]
    rfl
  filter_upwards [(Endpoint.indexAt_strictMono tail).tendsto_atTop.eventually bound,
    move.1 c hc, move.2] with i hi near fixed
  rw [clock] at near ⊢
  have result := hi (E.inputAt Z tail (Z.anchors.point i)) ⟨near, fixed⟩
  rw [Segment.atStart, Endpoint.inputAt_trans V.earlier tail]
  exact result.trans_eq (abs_of_pos (Real.exp_pos _))

theorem finalSelection.charge (sel : R.finalSelection V W O R.ambientReferenceTransverse pw)
    (start : O.Earlier E) (tail : E.Earlier Z)
    (powers : R.interiorPowers V.earlier V.sameFree pw)
    {γ : Space I.m} (paid : R.centerCharge γ) :
    Factors.moderate γ (fun i => I.field.scale (W.atStart (Z.anchors.point i)))
      (W.hitScale R.ambientReferenceTransverse) := by
  have same := R.augmented.2.2.2.1.current.choose
  let δ := γ ∘ Fin.cast same
  have mod : Factors.moderate δ (fun i => J.field.scale (R.hit i)) R.referenceTransverse :=
    paid same.symm
  obtain ⟨N, test⟩ := mod
  have both : Factors.moderate δ (fun i => J.field.scale (R.hit i)) R.referenceTransverse := ⟨N, test⟩
  have pos := sel.lower start tail powers same both (B := N) (test.mono fun _ h => h.1)
  have inv := sel.lower start tail powers same both.neg (B := N) (by
    filter_upwards [test] with i hi
    exact hi.2.trans_eq (Factors.exponential_neg δ (J.field.scale (R.hit i))).symm)
  have eq : δ ∘ Fin.cast same.symm = γ := by
    funext j
    simp only [δ, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self]
  have neg : (-δ) ∘ Fin.cast same.symm = -γ := congrArg Neg.neg eq
  refine ⟨N + 2, ?_⟩
  filter_upwards [pos, inv] with i a b
  rw [eq] at a
  rw [neg] at b
  exact ⟨a, b.trans_eq (Factors.exponential_neg γ (I.field.scale (W.atStart (Z.anchors.point i))))⟩

#print axioms finalSelection.lower
#print axioms finalSelection.charge

end LiftRequest
end Hilbert16.CleanRoom
