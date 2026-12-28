import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.PrefixNear
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RetestedReadings
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # A fixed radius for the retained readings at the later inputs

The prefix map takes a fixed neighborhood about each sufficiently
late anchor to the ordinary neighborhood at the retested start.
Only the retained free coordinates require an additional restriction
whose radius can depend on that anchor.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–245,383–400,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}

/-- The readings near the anchors, with the ordinary inputs of the start of every
nearby point within the radius of the readings of the start. -/
theorem readings_near_at (V : Segment X I E)
    (fixed : ∀ᶠ t in atTop, ∀ j,
      V.atStart (E.anchors.point t) (Fin.natAdd I.n (V.retention.free j)) =
        I.anchors.point (I.indexAt E V.earlier t) (Fin.natAdd I.n (V.retention.free j))) :
    ∃ c r : ℝ, 0 < c ∧ 0 < r ∧
      (∀ᶠ a in atTop, ∃ ε : ℝ, 0 < ε ∧
        ∀ x ∈ I.field.core.realDomain, dist (I.field.ordinaryInput x) I.b < r →
        (∀ j, dist (I.field.freeInput x (V.retention.free j))
          (I.field.freeInput (I.anchors.point a) (V.retention.free j)) < ε) → V.retention.reads x) ∧
      (∀ᶠ t in atTop, ∀ x ∈ E.field.core.realDomain, dist x (E.anchors.point t) < c →
        dist (I.field.ordinaryInput (V.atStart x)) I.b < r) ∧
      ∀ᶠ t in atTop, ∃ ε : ℝ, 0 < ε ∧
      ∀ x ∈ E.field.core.realDomain, dist x (E.anchors.point t) < c →
      (∀ j, dist (E.field.freeInput x (V.oldFree j))
        (E.field.freeInput (E.anchors.point t) (V.oldFree j)) < ε) →
      V.retention.reads (V.atStart x) := by
  obtain ⟨r, hr, read⟩ := V.initial.readings
  obtain ⟨c, hc, near⟩ := V.earlier.near_anchors (half_pos hr)
  have ht := (Endpoint.indexAt_strictMono V.earlier).tendsto_atTop
  have limits : ∀ᶠ a in atTop, dist (I.field.ordinaryInput (I.anchors.point a)) I.b < r / 2 :=
    I.anchors.ordinary_converges.eventually (ball_mem_nhds _ (half_pos hr))
  have ordinary : ∀ᶠ t in atTop, ∀ x ∈ E.field.core.realDomain, dist x (E.anchors.point t) < c →
      dist (I.field.ordinaryInput (V.atStart x)) I.b < r := by
    filter_upwards [ht.eventually limits, near] with t lim close x hx small
    have le : dist (I.field.ordinaryInput (V.atStart x))
        (I.field.ordinaryInput (I.anchors.point (I.indexAt E V.earlier t))) ≤
        dist (V.atStart x) (I.anchors.point (I.indexAt E V.earlier t)) :=
      (dist_pi_le_iff dist_nonneg).mpr fun i => dist_le_pi_dist _ _ (Fin.castAdd I.k i)
    exact (dist_triangle _ _ _).trans_lt
      ((add_lt_add (le.trans_lt (close x hx small)) lim).trans_eq (add_halves r))
  refine ⟨c, r, hc, hr, read, ordinary, ?_⟩
  filter_upwards [fixed, ht.eventually read, ht.eventually limits, near] with t eq h lim close
  obtain ⟨ε, hε, applyAt⟩ := h
  refine ⟨ε, hε, ?_⟩
  intro x hx small free
  apply applyAt _ (V.earlier.inside _ hx)
  · have le : dist (I.field.ordinaryInput (V.atStart x))
        (I.field.ordinaryInput (I.anchors.point (I.indexAt E V.earlier t))) ≤
        dist (V.atStart x) (I.anchors.point (I.indexAt E V.earlier t)) :=
      (dist_pi_le_iff dist_nonneg).mpr fun i => dist_le_pi_dist _ _ (Fin.castAdd I.k i)
    exact (dist_triangle _ _ _).trans_lt
      ((add_lt_add (le.trans_lt (close x hx small)) lim).trans_eq (add_halves r))
  · intro j
    change dist (V.atStart x (Fin.natAdd I.n (V.retention.free j)))
      (I.anchors.point _ (Fin.natAdd I.n (V.retention.free j))) < ε
    rw [← eq, atStart, V.earlier.read_free V.sameFree, V.earlier.read_free V.sameFree]
    exact free j

theorem readings_near (V : Segment X I E)
    (fixed : ∀ᶠ t in atTop, ∀ j,
      V.atStart (E.anchors.point t) (Fin.natAdd I.n (V.retention.free j)) =
        I.anchors.point (I.indexAt E V.earlier t) (Fin.natAdd I.n (V.retention.free j))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in atTop, ∃ ε : ℝ, 0 < ε ∧
      ∀ x ∈ E.field.core.realDomain, dist x (E.anchors.point t) < c →
      (∀ j, dist (E.field.freeInput x (V.oldFree j))
        (E.field.freeInput (E.anchors.point t) (V.oldFree j)) < ε) →
      V.retention.reads (V.atStart x) := by
  obtain ⟨c, _, hc, _, _, _, rest⟩ := V.readings_near_at fixed
  exact ⟨c, hc, rest⟩

#print axioms readings_near
#print axioms readings_near_at

end Hilbert16.CleanRoom.Segment
