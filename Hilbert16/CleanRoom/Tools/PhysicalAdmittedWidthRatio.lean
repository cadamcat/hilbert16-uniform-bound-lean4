import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JetsNear
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.PositiveWords
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.ReverseValue
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RoomNear
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StrictJets
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.TransverseTrack
import Hilbert16.CleanRoom.WidthEquation
import Hilbert16.CleanRoom.WidthFormation
import Hilbert16.EliminationCharts.FullReplayJets
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Small derivatives on an admitted segment of tracking points

Every finite derivative of the strict operand is uniformly small
on a nearby admitted segment, including absolute increments of
added free coordinates.
-/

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

theorem Tracks.admitted_segment_near (tr : Tracks B.point c x s)
    (inside : ∀ᶠ i in atTop, segment ℝ (x i) (y i) ⊆ (Y 0).core.realDomain)
    (near : Tendsto (fun i => y i-x i) atTop (𝓝 0)) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i in atTop, ∀ z ∈ segment ℝ (x i) (y i), z ∈ (Y 0).core.realDomain ∧
      (∀ j, dist (z (Fin.castAdd K j)) (c j) < r) ∧
      ∀ j, |z (Fin.natAdd N j)-B.point (s i) (Fin.natAdd N j)| ≤ 1 := by
  have rad : 0 < min r 1 / 2 := half_pos (lt_min hr one_pos)
  filter_upwards [inside,tr.near hr,tr.2.2 (1/2) (by norm_num),Metric.tendsto_nhds.mp near _ rad]
    with i hi ord free close z hz
  rw [dist_zero_right,← dist_eq_norm] at close
  have distance := (Metric.mem_closedBall.mp (segment_subset_closedBall_left _ _ hz)).trans_lt (by rwa [dist_comm])
  refine ⟨hi hz,(ord z (distance.trans_le (by exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)))).1,?_⟩
  intro j
  have step : |z (Fin.natAdd N j) - x i (Fin.natAdd N j)| ≤ dist z (x i) := by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist _ _ _
  have half : dist z (x i) < 1 / 2 := distance.trans_le (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  exact (abs_sub_le _ (x i (Fin.natAdd N j)) _).trans (by linarith [free j])

theorem StageHistory.strict_derivative_admitted_segment (H : StageHistory source Y B)
    (f : PacketFormula (d + 1) N M K) (ok : (H.packet f).isSome)
    (strict : PacketFormula.StrictArray ((H.packet f).get ok))
    (tr : Tracks B.point c x s) (inside : ∀ᶠ i in atTop, segment ℝ (x i) (y i) ⊆ (Y 0).core.realDomain)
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
    obtain ⟨cut, r, hr, deriv⟩ := H.jets_small_on_field f ok strict.positive st [j] 1 a ha
    obtain ⟨t, ht, dom⟩ :=
      room_of_restriction cut B 1
    filter_upwards [tr.admitted_segment_near inside near hr, tr.admitted_segment_near inside near ht,
      tr.1.eventually dom, tr.1.eventually deriv] with i h₁ h₂ hi hd z hz
    obtain ⟨mem, ord, close⟩ := h₂ z hz
    exact hd z (hi z mem ord close) (h₁ z hz).2.1 close
  obtain ⟨r, hr, dom⟩ :=
    room_of_restriction (H.packet_result _ (Option.some_get ok).symm).1 B 1
  filter_upwards [tr.admitted_segment_near inside near hr, tr.1.eventually dom,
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

theorem StageHistory.strict_admitted_segment (H : StageHistory source Y B)
    (f : PacketFormula (d + 1) N M K) (ok : (H.packet f).isSome)
    (strict : PacketFormula.StrictArray ((H.packet f).get ok))
    (tr : Tracks B.point c x s) (inside : ∀ᶠ i in atTop, segment ℝ (x i) (y i) ⊆ (Y 0).core.realDomain)
    (near : Tendsto (fun i => y i - x i) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, dist (H.value f (y i)) (H.value f (x i)) ≤ ε * dist (y i) (x i) := by
  filter_upwards [H.strict_derivative_admitted_segment f ok strict tr inside near hε] with i hi
  rw [dist_eq_norm, dist_eq_norm]
  exact (convex_segment (x i) (y i)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hi z hz).1.differentiableAt) (fun z hz => (hi z hz).2)
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)

namespace Width

variable {I : Endpoint source} {w : StageWidth I}

/-- The strict width changes by a vanishing relative amount on an
admitted segment of length at most a fixed multiple of its width.
The segment may vary added free inputs. -/
theorem Regular.ratio_on_admitted_segment (reg : w.Regular I)
    (calculus : Packages.FormulaPacketClosure source)
    {x y : ℕ → Space (I.n+I.k)} {s : ℕ → ℕ}
    (track : Tracks I.anchors.point I.b x s)
    (inside : ∀ᶠ a in atTop, segment ℝ (x a) (y a) ⊆ I.field.core.realDomain)
    (small : Tendsto (fun a => y a-x a) atTop (𝓝 0))
    (positive : ∀ᶠ a in atTop, 0 < w.current I (x a))
    {K : ℝ} (hK : 0 < K) (bound : ∀ᶠ a in atTop, dist (y a) (x a) ≤ K * w.current I (x a)) :
    Tendsto (fun a => w.current I (y a) / w.current I (x a)) atTop (𝓝 1) := by
  obtain ⟨ok,_,_⟩ := (calculus.1 I).1 w.formula reg.admissible
  have strict := reg.strict_coefficients (Option.some_get ok).symm
  rw [Metric.tendsto_nhds]
  intro ε he
  have loss : 0 < ε/(2*K) := div_pos he (by positivity)
  filter_upwards [I.history.strict_admitted_segment w.formula ok strict track inside small loss,positive,bound]
    with a ha hp hb
  change dist (w.current I (y a)) (w.current I (x a)) ≤ _ at ha
  rw [Real.dist_eq] at ha
  rw [Real.dist_eq,div_sub_one hp.ne',abs_div,abs_of_pos hp]
  apply (div_lt_iff₀ hp).mpr
  calc |w.current I (y a) - w.current I (x a)|
      ≤ (ε/(2*K)) * dist (y a) (x a) := ha
    _ ≤ (ε/(2*K)) * (K * w.current I (x a)) := mul_le_mul_of_nonneg_left hb loss.le
    _ = ε/2 * w.current I (x a) := by field_simp [hK.ne'] <;> ring
    _ < ε * w.current I (x a) := mul_lt_mul_of_pos_right (half_lt_self he) hp

end Width

#print axioms Tracks.admitted_segment_near
#print axioms StageHistory.strict_derivative_admitted_segment
#print axioms StageHistory.strict_admitted_segment
#print axioms Width.Regular.ratio_on_admitted_segment

end Hilbert16.CleanRoom
