import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
/-! # The common ordinary room at matched solved anchors -/

set_option autoImplicit false

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {E D : ScheduledPreparedEndpoint source} (p : ScheduledPreparedRetention E D)

/-- The retained free values of matched anchors place each ordinary
slice in both actual solved domains on a fixed closed ball.
Source: `04-calculus.tex:675–687,943–953,1121–1133`; `05-elimination.tex:254–269,319–332`. -/
theorem common_slice {sub : ℕ → ℕ}
    (anchors : ∀ᶠ a in atTop, p.project (D.anchors.point a) = E.anchors.point (sub a)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, ∀ t ∈ closedBall D.b r,
      let x := Fin.append t (packetFreeInput (D.anchors.point a))
      x ∈ D.field.core.realDomain ∧ p.project x ∈ E.field.core.realDomain := by
  let σ : Space D.n →L[ℝ] Space E.n := coordinateSelector p.ordinary
  have base : σ D.b = E.b := funext p.base
  have nearOld : ∀ᶠ t : Space D.n in 𝓝 D.b, σ t ∈ E.field.core.ordinaryDomain := by
    have tends := σ.continuous.tendsto D.b
    rw [base] at tends
    exact tends.eventually (E.field.core.ordinaryDomain_open.mem_nhds E.field.core.ordinary_contains)
  have nearNew : ∀ᶠ t : Space D.n in 𝓝 D.b, t ∈ D.field.core.ordinaryDomain :=
    D.field.core.ordinaryDomain_open.mem_nhds D.field.core.ordinary_contains
  have both : {t : Space D.n | t ∈ D.field.core.ordinaryDomain ∧ σ t ∈ E.field.core.ordinaryDomain} ∈ 𝓝 D.b :=
    nearNew.and nearOld
  obtain ⟨r, hr, room⟩ := Metric.mem_nhds_iff.mp both
  refine ⟨r / 2, half_pos hr, ?_⟩
  filter_upwards [anchors] with a atAnchor
  intro t ht x
  have ord := room (closedBall_subset_ball (half_lt_self hr) ht)
  have source := (D.field.core.real_domain_product _).mp (D.anchors.admissible a)
  have retained := (E.field.core.real_domain_product _).mp (E.anchors.admissible (sub a))
  refine ⟨(D.field.core.real_domain_product x).mpr ?_, (E.field.core.real_domain_product (p.project x)).mpr ?_⟩
  · simpa only [x, Fin.append_left, Fin.append_right, packetFreeInput] using And.intro ord.1 source.2
  · have oldOrd : (fun i => p.project x (Fin.castAdd E.k i)) = σ t := by
      funext i
      simp only [ScheduledPreparedRetention.project, Fin.append_left, x, coordinateSelector_apply, σ]
    have oldFree : packetFreeInput (p.project x) = packetFreeInput (E.anchors.point (sub a)) := by
      rw [← atAnchor]
      funext i
      simp only [ScheduledPreparedRetention.project, packetFreeInput, Fin.append_right, x]
    refine ⟨oldOrd.symm ▸ ord.2, ?_⟩
    change packetFreeInput (p.project x) ∈ E.field.core.freeDomain
    rw [oldFree]
    exact retained.2

/-- An open condition on a compact ordinary slice persists on a
neighborhood of its fixed free value.
Source: `04-calculus.tex:675–687,943–953`; `05-elimination.tex:254–269`. -/
theorem free_room_of_compact_slice {l e : ℕ} {U : Set (Space (l + e))} (openU : IsOpen U)
    (K : Set (Space l)) (compact : IsCompact K) (w : Space e)
    (slice : ∀ t ∈ K, Fin.append t w ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ K, ∀ v ∈ ball w ε, Fin.append t v ∈ U := by
  let lift (z : Space l × Space e) := Fin.append z.1 z.2
  have continuous : Continuous lift := (Fin.appendIsometry (α := ℝ) l e).continuous
  have contained : K ×ˢ ({w} : Set (Space e)) ⊆ lift ⁻¹' U := by
    rintro ⟨t, v⟩ ⟨ht, hv⟩
    have eq : v = w := hv
    subst v
    exact slice t ht
  obtain ⟨I, J, _, openJ, intoI, atW, product⟩ :=
    generalized_tube_lemma compact isCompact_singleton (openU.preimage continuous) contained
  obtain ⟨ε, positive, small⟩ := Metric.mem_nhds_iff.mp (openJ.mem_nhds (atW (mem_singleton w)))
  refine ⟨ε, positive, fun t ht v hv => ?_⟩
  change (t, v) ∈ lift ⁻¹' U
  exact product ⟨intoI ht, small hv⟩

#print axioms common_slice
#print axioms free_room_of_compact_slice

end Hilbert16.CleanRoom.ScheduledPreparedRetention
