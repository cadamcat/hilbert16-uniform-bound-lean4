import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.FrozenInto
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.MatchedRoomHistory
import Hilbert16.CleanRoom.Tools.PlanRealization
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.RoomHistory
import Hilbert16.CleanRoom.Tools.RoomSteps
import Hilbert16.CleanRoom.Tools.SliceCorrectionRegime
import Hilbert16.CleanRoom.Tools.TubeAlongChain
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
/-! # Moved anchors in the room of a chart whose cuts keep tubes

Along a selection of the anchors of a chart, points moved by a vanishing amount
which fixes the original free inputs lie eventually in the real domain, once
every explicit cut of the chart keeps the tube of admitted points and the moved
points are admitted. The first chart contains the unit slice about its anchors,
which the anchors of the chart track, so the moved points start in the first
free room; the tube carries them to the free room of the chart.
Source: `04-calculus.tex:1121–1125`, `05-elimination.tex:96–98,110–115,598–605,624–626`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Moved anchors of a chart whose cuts keep tubes lie eventually in its room. -/
theorem room_of_tubes (D : Endpoint source) (old : Space D.k → Prop)
    (cuts : ∀ q ∈ D.path, q.TubesSlice old)
    {c : ℕ → ℕ} (hc : StrictMono c) {ζ : ℕ → Space (D.n + D.k)}
    (small : Tendsto ζ atTop (𝓝 0))
    (fixed : ∀ a i, ζ a (Fin.natAdd D.n (D.oldFree i)) = 0)
    (admitted : ∀ᶠ a in atTop, old (D.field.freeInput (D.anchors.point (c a) + ζ a))) :
    ∀ᶠ a in atTop, D.anchors.point (c a) + ζ a ∈ D.field.core.realDomain := by
  have hk : D.first.k = D.k := D.first_k
  have domain := D.history.chain.initialFreeDomain_heq
  change HEq D.history.chain.initialFreeDomain D.first.field.core.freeDomain at domain
  have transport {a a' : ℕ} (eq : a'=a) {U : Set (Space a)} {V : Set (Space a')} (h : HEq U V) :
      U = (fun x : Space a => fun j : Fin a' => x (Fin.cast eq j)) ⁻¹' V := by
    subst a'
    obtain rfl := eq_of_heq h
    rfl
  have initialRoom := transport hk domain
  have tube := D.history.chain.tubeKept_of_positions old cuts
  let h := D.first_earlier
  obtain ⟨hk', flow⟩ := Endpoint.inputAt_free h
  have tr := h.tracks_anchors
  have late : Tendsto (D.first.indexAt D h ∘ c) atTop atTop :=
    ((Endpoint.indexAt_strictMono h).comp hc).tendsto_atTop
  have shiftSmall : ∀ᶠ a in atTop, ∀ j : Fin D.k, |ζ a (Fin.natAdd D.n j)| < 1 / 2 := by
    apply eventually_all.mpr
    intro j
    have t := (tendsto_pi_nhds.mp small (Fin.natAdd D.n j)).abs
    rw [Pi.zero_apply, abs_zero] at t
    exact t.eventually (gt_mem_nhds (by norm_num))
  have ord : Tendsto (fun a => D.field.ordinaryInput (D.anchors.point (c a) + ζ a)) atTop (𝓝 D.b) := by
    apply tendsto_pi_nhds.mpr
    intro j
    have h1 := tendsto_pi_nhds.mp (D.anchors.ordinary_converges.comp hc.tendsto_atTop) j
    have h2 := tendsto_pi_nhds.mp small (Fin.castAdd D.k j)
    have h3 := h1.add h2
    simp only [Function.comp_apply, Pi.zero_apply, add_zero] at h3
    exact h3
  filter_upwards [tube (reindex D.anchors c hc) 1, admitted, shiftSmall,
    late.eventually D.firstSlice, hc.tendsto_atTop.eventually (tr.2.2 (1/2) (by norm_num)),
    ord.eventually (D.field.core.ordinaryDomain_open.mem_nhds D.field.core.ordinary_contains)]
    with a access adm sh sl trk ordinary
  apply (D.field.core.real_domain_product _).mpr
  refine ⟨ordinary, access (D.field.freeInput (D.anchors.point (c a) + ζ a)) ?_ (fun i => ?_) adm⟩
  · rw [initialRoom]
    apply sl
    · apply (dist_pi_lt_iff one_pos).mpr
      intro j
      have t := trk j
      have f := flow (D.anchors.point (c a)) (Fin.cast hk j)
      simp only [Fin.cast_cast, Fin.cast_eq_self] at f
      rw [Function.comp_apply, f] at t
      have s := sh (Fin.cast hk j)
      rw [Real.dist_eq]
      change |(D.anchors.point (c a) + ζ a) (Fin.natAdd D.n (Fin.cast hk j)) -
        D.first.anchors.point (D.first.indexAt D h (c a)) (Fin.natAdd D.first.n j)| < 1
      rw [Pi.add_apply]
      have tri := abs_add_le (D.anchors.point (c a) (Fin.natAdd D.n (Fin.cast hk j)) -
        D.first.anchors.point (D.first.indexAt D h (c a)) (Fin.natAdd D.first.n j))
        (ζ a (Fin.natAdd D.n (Fin.cast hk j)))
      have e : D.anchors.point (c a) (Fin.natAdd D.n (Fin.cast hk j)) -
          D.first.anchors.point (D.first.indexAt D h (c a)) (Fin.natAdd D.first.n j) +
          ζ a (Fin.natAdd D.n (Fin.cast hk j)) =
          D.anchors.point (c a) (Fin.natAdd D.n (Fin.cast hk j)) +
          ζ a (Fin.natAdd D.n (Fin.cast hk j)) -
          D.first.anchors.point (D.first.indexAt D h (c a)) (Fin.natAdd D.first.n j) := by ring
      rw [e] at tri
      have t' : |D.anchors.point (c a) (Fin.natAdd D.n (Fin.cast hk j)) -
          D.first.anchors.point (D.first.indexAt D h (c a)) (Fin.natAdd D.first.n j)| < 1/2 := by
        have := t
        simpa [Fin.cast_eq_self] using this
      linarith
    · intro i
      obtain ⟨hkk, oldSame⟩ := h.oldFree
      have pos : Fin.cast hk (D.first.oldFree i) = D.oldFree i := by
        rw [← oldSame i]
      change (D.anchors.point (c a) + ζ a) (Fin.natAdd D.n (Fin.cast hk (D.first.oldFree i))) =
        D.first.anchors.point (D.first.indexAt D h (c a)) (Fin.natAdd D.first.n (D.first.oldFree i))
      rw [pos, Pi.add_apply, fixed, add_zero]
      exact (h.anchor_original_free (c a) i).symm
  · change |(D.anchors.point (c a) + ζ a) (Fin.natAdd D.n i) - D.anchors.point (c a) (Fin.natAdd D.n i)| ≤ 1
    rw [Pi.add_apply, add_sub_cancel_left]
    exact (sh i).le.trans (by norm_num)

#print axioms room_of_tubes

end Hilbert16.CleanRoom.Endpoint
