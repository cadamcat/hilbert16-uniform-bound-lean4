import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Tools.AlignedRealizationReplay
import Hilbert16.CleanRoom.Tools.RestrictionAddedTrace
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.StageAddedInputs
/-! # The exogenous anchors of a member read after a replayed prefix

A member of the composed family is a replayed prefix from the realization `J₁`
to a realization `K` of the smaller block's start, followed by a member of the
smaller family from `K`. Its exogenous inputs are the inputs of `J₁` outside the
realization's comparison. The replayed prefix passes them on to the inputs of
`K` outside the comparison at the end: the added ordinary inputs stand in front
and every paired interchange fixes them, and free inputs are read by position.
These are the exogenous inputs of the smaller member, whose anchors are kept
there, and the replay keeps the added inputs of the anchors of `J₁`. So the
exogenous anchors of the composed member are kept at its completed hits.
Source: `05-elimination.tex:84–98,598–605,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

private theorem range_cast_heq_free {a b c d : ℕ} (f : Fin a ↪o Fin b) (g : Fin c ↪o Fin d) (h : HEq f g)
    (hac : a = c) (hbd : b = d) (j : Fin b) : j ∈ range f ↔ Fin.cast hbd j ∈ range g := by
  subst hac
  subst hbd
  cases eq_of_heq h
  simp

/-- The exogenous anchors of a member made of a replayed prefix and a member
of the smaller family are kept, when those of the smaller member are kept and
the replay keeps the added inputs of the realization's anchors. -/
theorem Layout.exogenous_kept_prepend {X J I' J₁ K D₀ E : Endpoint source}
    (Pre : Segment X J₁ K) (C' : Segment D₀ K E) {e r e' r' : ℕ}
    (L : Layout (Pre.extend C'.suffix) e r) (L' : Layout C' e' r')
    {p : Retention J J₁} {out : Retention I' K} {w : ℕ → ℕ} (before : J.Earlier I')
    (same : out.sameInsertion p) (passOut : out.Passive) (added : out.KeepsAddedAt J₁ w)
    (index : J₁.indexAt K Pre.earlier = w)
    (passFront : ∀ (x : Space (K.n + K.k)) (l : Fin J₁.n) (l' : Fin K.n), l'.val = l.val →
      l.val < J₁.n - J.n → J₁.inputAt K Pre.earlier x (Fin.castAdd J₁.k l) = x (Fin.castAdd K.k l'))
    (exo : ∀ j, j ∈ range L.exogenous ↔ j ∉ range p.position)
    (exo' : ∀ j, j ∈ range L'.exogenous ↔ j ∉ range out.position)
    (kept : L'.ExogenousAnchorsKept) : L.ExogenousAnchorsKept := by
  have pass : p.Passive := same.2.2.1
  have count : K.n - I'.n = J₁.n - J.n := same.2.2.2.symm
  obtain ⟨hk₁, _⟩ := Endpoint.inputAt_free Pre.earlier
  obtain ⟨hk₀, _⟩ := Endpoint.inputAt_free before
  filter_upwards [kept] with a ha
  intro j
  have hj : L.exogenous j ∉ range p.position := (exo _).mp ⟨j, rfl⟩
  have start : (Pre.extend C'.suffix).atStart (E.anchors.point a) =
      J₁.inputAt K Pre.earlier (C'.atStart (E.anchors.point a)) := by
    rw [Segment.extend_atStart]
    rfl
  have idx : J₁.indexAt E (Pre.extend C'.suffix).earlier a = w (K.indexAt E C'.earlier a) := by
    rw [← index]
    exact congrFun (Endpoint.indexAt_trans Pre.earlier C'.earlier) a
  rw [start, idx]
  generalize L.exogenous j = l at hj ⊢
  induction l using Fin.addCases with
  | left l =>
    have small : l.val < J₁.n - J.n :=
      (pass.ordinary_not_range l).mp ((Retention.position_ordinary_not_range l).mp hj)
    have lt : l.val < K.n := by omega
    let l' : Fin K.n := ⟨l.val, lt⟩
    rw [passFront _ l l' rfl small]
    have notIn : l' ∉ range out.ordinary := (passOut.ordinary_not_range l').mpr (by
      show l.val < K.n - I'.n
      omega)
    obtain ⟨j', hj'⟩ := (exo' _).mpr ((Retention.position_ordinary_not_range l').mpr notIn)
    rw [← hj', ha j', hj']
    exact (added (K.indexAt E C'.earlier a)).2.1 l' l rfl notIn
  | right l =>
    have free : l ∉ range p.free := (Retention.position_free_not_range l).mp hj
    let l' : Fin K.k := Fin.cast hk₁ l
    rw [Endpoint.inputAt_free_at Pre.earlier _ l l' rfl]
    have notIn : l' ∉ range out.free := fun mem =>
      free ((range_cast_heq_free p.free out.free same.2.1 hk₀ hk₁ l).mpr mem)
    obtain ⟨j', hj'⟩ := (exo' _).mpr ((Retention.position_free_not_range l').mpr notIn)
    rw [← hj', ha j', hj']
    exact (added (K.indexAt E C'.earlier a)).2.2 l' l rfl notIn

#print axioms Layout.exogenous_kept_prepend

end Hilbert16.CleanRoom
