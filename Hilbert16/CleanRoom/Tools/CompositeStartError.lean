import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AmbientProjection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.ChainInputAlong
import Hilbert16.CleanRoom.Tools.CompletedRecordError
import Hilbert16.CleanRoom.Tools.LateAddedAlong
import Hilbert16.CleanRoom.Tools.RestrictionAddedTrace
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRegimeMaps
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.StageAddedInputs
import Hilbert16.CleanRoom.Tools.StageStart
/-! # The records of a composite member at the anchors of its start

A member of the composite block is a replay of the composite continuation on a
realization of its start, followed by a member of the smaller family. Each
record of the composite start is either retained by the replay of the smaller
block's start, and then read from the inputs of the old chart of the smaller
block, which the two points compared agree on, or added by that replay, and
then passed unchanged by the continuation: the composite start holds the inputs
which it adds in front. So every record differs from its reference at the
anchors of the start by at most what a record of the smaller member differs
from its own reference.
Source: `05-elimination.tex:84–98,383–401,636–673,793–816,943–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- At two points of the smaller member's start which agree on the inputs of the
old chart of the smaller block, each input of the composite start read through
the replay agrees, or differs as an input of the smaller start which that block
adds. -/
theorem Retention.composite_coordinate {X' J J₁ I' K D : Endpoint source}
    {q₂ : Retention X' J} {BD : Retention D I'} {p : Retention J J₁} {out : Retention I' K}
    (later₂ : J.Earlier I') (laterD : X'.Earlier D) (new : J₁.Earlier K)
    (passive₂ : q₂.Passive) (passiveB : BD.Passive) (cnt₂ : J.n - X'.n = I'.n - D.n) (hk : J.k = I'.k)
    (freshEq : q₂.freshFree = BD.freshFree) (inputs₂ : J.KeepsFirstInputs I' later₂ (J.n - X'.n))
    {y z : Space (K.n + K.k)}
    (hAy : q₂.project (p.project (J₁.inputAt K new y)) = X'.inputAt D laterD ((BD.compose out).project y))
    (hAz : q₂.project (p.project (J₁.inputAt K new z)) = X'.inputAt D laterD ((BD.compose out).project z))
    (hBy : p.project (J₁.inputAt K new y) = J.inputAt I' later₂ (out.project y))
    (hBz : p.project (J₁.inputAt K new z) = J.inputAt I' later₂ (out.project z))
    (same : (BD.compose out).project y = (BD.compose out).project z) (c : Fin (J.n + J.k)) :
    p.project (J₁.inputAt K new y) c = p.project (J₁.inputAt K new z) c ∨
      ∃ c' : Fin (I'.n + I'.k), c' ∉ range BD.position ∧
        p.project (J₁.inputAt K new y) c - p.project (J₁.inputAt K new z) c =
          y (out.position c') - z (out.position c') := by
  by_cases hc : c ∈ range q₂.position
  · obtain ⟨x', rfl⟩ := hc
    left
    have ey := congrFun hAy x'
    have ez := congrFun hAz x'
    rw [q₂.project_eq] at ey ez
    change p.project (J₁.inputAt K new y) (q₂.position x') = _ at ey
    change p.project (J₁.inputAt K new z) (q₂.position x') = _ at ez
    rw [ey, ez, same]
  · right
    induction c using Fin.addCases with
    | left l =>
      have hl : l ∉ range q₂.ordinary := (Retention.position_ordinary_not_range l).mp hc
      have hlt : l.val < J.n - X'.n := (passive₂.ordinary_not_range l).mp hl
      have lI : l.val < I'.n := by omega
      let l' : Fin I'.n := ⟨l.val, lI⟩
      refine ⟨Fin.castAdd I'.k l', ?_, ?_⟩
      · rw [Retention.position_ordinary_not_range, passiveB.ordinary_not_range]
        change l.val < I'.n - D.n
        omega
      · rw [hBy, hBz, inputs₂ _ l l' rfl hlt, inputs₂ _ l l' rfl hlt, out.project_eq]
        rfl
    | right j =>
      have hj : j ∉ range q₂.free := (Retention.position_free_not_range j).mp hc
      let j' : Fin I'.k := Fin.cast hk j
      refine ⟨Fin.natAdd I'.n j', ?_, ?_⟩
      · rw [Retention.position_free_not_range]
        rintro ⟨i, hi⟩
        have fresh : j.val ∈ q₂.freshFree := fun i h => hj ⟨i, Fin.ext h⟩
        rw [freshEq] at fresh
        exact fresh i (by rw [hi]; rfl)
      · rw [hBy, hBz, Endpoint.inputAt_free_at later₂ _ j j' rfl, Endpoint.inputAt_free_at later₂ _ j j' rfl,
          out.project_eq]
        rfl

set_option maxHeartbeats 2000000 in
/-- The records of a composite member at the anchors of its start are as close
to their references as the records of the smaller member at the anchors of its
own start, when the start of the smaller member and its anchors agree on the
inputs of the old chart of the smaller block and both read the composite start
through the replay. -/
theorem Layout.composite_start_error {X X' J J₁ I' K D E : Endpoint source}
    {q₂ : Retention X' J} {BD : Retention D I'} {p : Retention J J₁} {out : Retention I' K}
    (later₂ : J.Earlier I') (laterD : X'.Earlier D) (new : J₁.Earlier K)
    (passive₂ : q₂.Passive) (passiveB : BD.Passive) (cnt₂ : J.n - X'.n = I'.n - D.n) (hk : J.k = I'.k)
    (freshEq : q₂.freshFree = BD.freshFree) (inputs₂ : J.KeepsFirstInputs I' later₂ (J.n - X'.n))
    (C' : Segment D K E) {e' r' : ℕ} (L' : Layout C' e' r') {refsD : Fin r' ↪ Fin (I'.n + I'.k)}
    (refsB : ∀ c, c ∈ range refsD ↔ c ∉ range BD.position)
    (recordsD : ∀ j, L'.records j = out.position (refsD j))
    {Cc : Segment X J₁ E} {e r : ℕ} (L : Layout Cc e r) {refs : Fin r ↪ Fin (J.n + J.k)}
    (records : ∀ j, L.records j = p.position (refs j))
    (pointY : ∀ᶠ a in atTop,
      q₂.project (p.project (J₁.inputAt K new (C'.atStart (E.anchors.point a)))) =
          X'.inputAt D laterD ((BD.compose out).project (C'.atStart (E.anchors.point a))) ∧
        p.project (J₁.inputAt K new (C'.atStart (E.anchors.point a))) =
          J.inputAt I' later₂ (out.project (C'.atStart (E.anchors.point a))))
    (pointK : ∀ᶠ a in atTop,
      q₂.project (p.project (J₁.inputAt K new (K.anchors.point (K.indexAt E C'.earlier a)))) =
          X'.inputAt D laterD ((BD.compose out).project (K.anchors.point (K.indexAt E C'.earlier a))) ∧
        p.project (J₁.inputAt K new (K.anchors.point (K.indexAt E C'.earlier a))) =
          J.inputAt I' later₂ (out.project (K.anchors.point (K.indexAt E C'.earlier a))))
    (same : ∀ᶠ a in atTop, (BD.compose out).project (C'.atStart (E.anchors.point a)) =
      (BD.compose out).project (K.anchors.point (K.indexAt E C'.earlier a)))
    (kept : ∀ᶠ a in atTop, J₁.inputAt K new (K.anchors.point (K.indexAt E C'.earlier a)) =
      J₁.anchors.point (J₁.indexAt E Cc.earlier a))
    {ρ ρ' : ℕ → ℝ} (scale : ∀ᶠ a in atTop, ρ' a = ρ a) {accuracy : ℕ}
    (own : L'.RecordError ρ (fun a j => K.anchors.point (K.indexAt E C'.earlier a) (L'.records j)) accuracy) :
    L.RecordError ρ' (fun a j => J₁.anchors.point (J₁.indexAt E Cc.earlier a) (L.records j)) accuracy := by
  obtain ⟨K₀, hK₀, bound⟩ := own
  refine ⟨K₀, hK₀, ?_⟩
  filter_upwards [bound, pointY, pointK, same, kept, scale] with a hb hy hz hs hkept hsc
  obtain ⟨hAy, hBy⟩ := hy
  obtain ⟨hAz, hBz⟩ := hz
  rw [hsc]
  refine le_trans ?_ hb
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  have e₁ : L.record (E.anchors.point a) j =
      p.project (J₁.inputAt K new (C'.atStart (E.anchors.point a))) (refs j) := by
    rw [p.project_eq]
    change J₁.inputAt E (new.trans C'.earlier) (E.anchors.point a) (L.records j) =
      J₁.inputAt K new (K.inputAt E C'.earlier (E.anchors.point a)) (p.position (refs j))
    rw [Endpoint.inputAt_trans new C'.earlier, records]
    rfl
  have e₂ : J₁.anchors.point (J₁.indexAt E Cc.earlier a) (L.records j) =
      p.project (J₁.inputAt K new (K.anchors.point (K.indexAt E C'.earlier a))) (refs j) := by
    rw [p.project_eq, hkept, records]
    rfl
  rw [Pi.sub_apply, e₁, e₂]
  rcases Retention.composite_coordinate later₂ laterD new passive₂ passiveB cnt₂ hk freshEq inputs₂
    hAy hAz hBy hBz hs (refs j) with h | ⟨c', hc', hd⟩
  · rw [h, sub_self, norm_zero]
    exact norm_nonneg _
  · obtain ⟨j', hj'⟩ := (refsB c').mpr hc'
    rw [hd, ← hj', ← recordsD j']
    exact norm_le_pi_norm (L'.record (E.anchors.point a) -
      fun j => K.anchors.point (K.indexAt E C'.earlier a) (L'.records j)) j'

/-- The two points compared by the record transfer: the start of the smaller
member and the anchors of its start both read the composite start through the
replay, and agree on the inputs of the old chart of the smaller block. -/
theorem Retention.composite_points {X' J J₁ I' K D E : Endpoint source}
    {q₂ : Retention X' J} {BD : Retention D I'} {p : Retention J J₁} {out : Retention I' K}
    (later₂ : J.Earlier I') (laterD : X'.Earlier D) (new : J₁.Earlier K)
    (mapsB : BD.AlongFree fun z => q₂.project (J.inputAt I' later₂ z) = X'.inputAt D laterD (BD.project z))
    (mapsA : out.AlongFree fun z => p.project (J₁.inputAt K new z) = J.inputAt I' later₂ (out.project z))
    (matchOut : out.MatchesAlongFree) (through : BD.AdmitsThrough out)
    (C' : Segment D K E) (hitsC' : C'.Hits) (proj : ∀ z : Space (K.n + K.k), C'.retention.project z = (BD.compose out).project z)
    (startC' : C'.retention.Starts C'.clock) :
    (∀ᶠ a in atTop,
      q₂.project (p.project (J₁.inputAt K new (C'.atStart (E.anchors.point a)))) =
          X'.inputAt D laterD ((BD.compose out).project (C'.atStart (E.anchors.point a))) ∧
        p.project (J₁.inputAt K new (C'.atStart (E.anchors.point a))) =
          J.inputAt I' later₂ (out.project (C'.atStart (E.anchors.point a)))) ∧
    (∀ᶠ a in atTop,
      q₂.project (p.project (J₁.inputAt K new (K.anchors.point (K.indexAt E C'.earlier a)))) =
          X'.inputAt D laterD ((BD.compose out).project (K.anchors.point (K.indexAt E C'.earlier a))) ∧
        p.project (J₁.inputAt K new (K.anchors.point (K.indexAt E C'.earlier a))) =
          J.inputAt I' later₂ (out.project (K.anchors.point (K.indexAt E C'.earlier a)))) ∧
    (∀ᶠ a in atTop, (BD.compose out).project (C'.atStart (E.anchors.point a)) =
      (BD.compose out).project (K.anchors.point (K.indexAt E C'.earlier a))) := by
  have mapsAB := Retention.AlongFree.compose mapsB mapsA matchOut through
  have tend : Tendsto (K.indexAt E C'.earlier) atTop atTop :=
    (Endpoint.indexAt_strictMono C'.earlier).tendsto_atTop
  have admY : ∀ x ∈ E.field.core.realDomain, (BD.compose out).FreeAdmitted (C'.atStart x) := by
    intro x hx
    have h : C'.retention.project (C'.atStart x) ∈ D.field.core.realDomain := hitsC'.inside hx
    rw [proj] at h
    exact ((D.field.core.real_domain_product _).mp h).2
  have admK : ∀ᶠ b in atTop, (BD.compose out).FreeAdmitted (K.anchors.point b) := by
    filter_upwards [startC'.project_anchors] with b hb
    unfold Retention.FreeAdmitted
    rw [← proj, hb]
    exact ((D.field.core.real_domain_product _).mp (D.anchors.admissible _)).2
  have both : ∀ z : Space (K.n + K.k),
      (p.project (J₁.inputAt K new z) = J.inputAt I' later₂ (out.project z) ∧
        q₂.project (J.inputAt I' later₂ (out.project z)) = X'.inputAt D laterD (BD.project (out.project z))) →
      q₂.project (p.project (J₁.inputAt K new z)) = X'.inputAt D laterD ((BD.compose out).project z) ∧
        p.project (J₁.inputAt K new z) = J.inputAt I' later₂ (out.project z) := by
    rintro z ⟨hB, hA⟩
    refine ⟨?_, hB⟩
    rw [hB, hA, Retention.compose_project]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [mapsAB.on_earlier C'.earlier E.anchors] with a h
    exact both _ (h (admY _ (E.anchors.admissible a))).self_of_nhds
  · filter_upwards [tend.eventually (mapsAB K.anchors), tend.eventually admK] with a h hadm
    exact both _ (h hadm).self_of_nhds
  · filter_upwards [tend.eventually startC'.project_anchors] with a hb
    rw [← proj, ← proj, hb]
    exact hitsC'.exact_hit a

#print axioms Retention.composite_points
#print axioms Retention.composite_coordinate
#print axioms Layout.composite_start_error

end Hilbert16.CleanRoom
