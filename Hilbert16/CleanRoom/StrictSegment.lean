import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JetsNear
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.PositiveWords
import Hilbert16.CleanRoom.ReverseValue
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RoomNear
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StrictJets
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.TransverseTrack
import Hilbert16.CleanRoom.WidthEquation
import Hilbert16.EliminationCharts.FullReplayJets
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Small derivatives between two nearby readings of a strict operand

At common free inputs the ordinary segment lies in the same regime.
Every coordinate derivative of a strict operand tends to zero there.
Combining these finitely many bounds gives any prescribed Lipschitz
constant on the segment.
Source: `05-elimination.tex:120–135,283–302,383–400,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts

variable {T Tag : Type} {m k n M K N d : ℕ} {F : FlagSignature m k} {b : Space n}
  {G : FlagSignature M K} {c : Space N}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} {x y : ℕ → Space (N + K)} {s : ℕ → ℕ}

theorem Tracks.segment_near (tr : Tracks B.point c x s)
    (inside : ∀ᶠ i in atTop, x i ∈ (Y 0).core.realDomain)
    (free : ∀ᶠ i in atTop, y i ∈ frozenSlice id x i)
    (near : Tendsto (fun i => y i - x i) atTop (𝓝 0)) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i in atTop, ∀ z ∈ segment ℝ (x i) (y i), z ∈ (Y 0).core.realDomain ∧
      (∀ j, dist (z (Fin.castAdd K j)) (c j) < r) ∧
      ∀ j, |z (Fin.natAdd N j) - B.point (s i) (Fin.natAdd N j)| ≤ 1 := by
  obtain ⟨δ, hδ, sub⟩ := Metric.isOpen_iff.mp
    (Y 0).core.ordinaryDomain_open c (Y 0).core.ordinary_contains
  have pos := lt_min hr hδ
  filter_upwards [inside, free, tr.near pos, tr.2.2 1 one_pos,
    Metric.tendsto_nhds.mp near _ (half_pos pos)] with i hi hf ht hb hd z hz
  rw [dist_zero_right, ← dist_eq_norm] at hd
  have close : dist z (x i) < min r δ / 2 := by
    have le := Metric.mem_closedBall.mp (segment_subset_closedBall_left _ _ hz)
    exact le.trans_lt (by rwa [dist_comm])
  have ord := (ht z close).1
  have same := (frozenSlice_convex id x i).segment_subset (frozenSlice_anchor _ _ i) hf hz
  refine ⟨((Y 0).core.real_domain_product _).mpr ⟨sub ?_, ?_⟩,
    fun j => (ord j).trans_le (min_le_left _ _), fun j => ?_⟩
  · exact mem_ball.mpr ((dist_pi_lt_iff hδ).mpr fun j => (ord j).trans_le (min_le_right _ _))
  · have eq : (fun j => z (Fin.natAdd N j)) = fun j => x i (Fin.natAdd N j) := funext same
    rw [eq]
    exact (((Y 0).core.real_domain_product _).mp hi).2
  · rw [show z (Fin.natAdd N j) = x i (Fin.natAdd N j) from same j]
    exact (hb j).le

theorem StageHistory.strict_derivative_segment (H : StageHistory source Y B)
    (f : PacketFormula (d + 1) N M K) (ok : (H.packet f).isSome)
    (strict : PacketFormula.StrictArray ((H.packet f).get ok))
    (tr : Tracks B.point c x s) (inside : ∀ᶠ i in atTop, x i ∈ (Y 0).core.realDomain)
    (free : ∀ᶠ i in atTop, y i ∈ frozenSlice id x i)
    (near : Tendsto (fun i => y i - x i) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ z ∈ segment ℝ (x i) (y i), AnalyticAt ℝ (H.value f) z ∧
      ‖fderiv ℝ (H.value f) z‖ ≤ ε := by
  let D := ((N + K : ℕ) : ℝ)
  let a := ε / (D + 1)
  have ha : 0 < a := by unfold a D; positivity
  have pay : D * a ≤ ε := by
    unfold a
    rw [← mul_div_assoc, div_le_iff₀ (by unfold D; positivity)]
    nlinarith
  have st : ∀ sign ν, (((H.packet f).get ok).core.tree.array sign).coeff ν ≠ 0 → 0 < ν :=
    fun sign ν ne => not_le.mp fun le => ne (strict sign ν le)
  have each (j : Fin (N + K)) :
      ∀ᶠ i in atTop, ∀ z ∈ segment ℝ (x i) (y i), |ambientJet [j] (H.value f) z| ≤ a := by
    obtain ⟨jetCut, r, hr, deriv⟩ := H.jets_small_on_field f ok strict.positive st [j] 1 a ha
    obtain ⟨t, ht, dom⟩ :=
      room_of_restriction jetCut B 1
    filter_upwards [tr.segment_near inside free near hr, tr.segment_near inside free near ht,
      tr.1.eventually dom, tr.1.eventually deriv] with i h₁ h₂ hi hd z hz
    obtain ⟨mem, ord, close⟩ := h₂ z hz
    exact hd z (hi z mem ord close) (h₁ z hz).2.1 close
  obtain ⟨r, hr, dom⟩ :=
    room_of_restriction (H.packet_result _ (Option.some_get ok).symm).1 B 1
  filter_upwards [tr.segment_near inside free near hr, tr.1.eventually dom,
    Filter.eventually_all.mpr each] with i hi chart hj
  have analytic (z) (hz : z ∈ segment ℝ (x i) (y i)) : AnalyticAt ℝ (H.value f) z := by
    obtain ⟨mem, ord, close⟩ := hi z hz
    exact H.analytic_on_room f ok z (chart z mem ord close)
  intro z hz
  refine ⟨analytic z hz, ?_⟩
  rw [← norm_iteratedFDeriv_one]
  refine (norm_iteratedFDeriv_le_words (analytic z hz) 1 a ha.le ?_).trans (by rw [pow_one]; exact pay)
  intro w hw
  obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp hw
  exact hj j z hz

theorem StageHistory.strict_segment (H : StageHistory source Y B)
    (f : PacketFormula (d + 1) N M K) (ok : (H.packet f).isSome)
    (strict : PacketFormula.StrictArray ((H.packet f).get ok))
    (tr : Tracks B.point c x s) (inside : ∀ᶠ i in atTop, x i ∈ (Y 0).core.realDomain)
    (free : ∀ᶠ i in atTop, y i ∈ frozenSlice id x i)
    (near : Tendsto (fun i => y i - x i) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, dist (H.value f (y i)) (H.value f (x i)) ≤ ε * dist (y i) (x i) := by
  filter_upwards [H.strict_derivative_segment f ok strict tr inside free near hε] with i hi
  rw [dist_eq_norm, dist_eq_norm]
  exact (convex_segment (x i) (y i)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hi z hz).1.differentiableAt) (fun z hz => (hi z hz).2)
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)

#print axioms StageHistory.strict_derivative_segment
#print axioms Tracks.segment_near
#print axioms StageHistory.strict_segment

end Hilbert16.CleanRoom
