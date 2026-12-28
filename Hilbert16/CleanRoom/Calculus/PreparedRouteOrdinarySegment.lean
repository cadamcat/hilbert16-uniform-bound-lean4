import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteFrozenLimit
import Hilbert16.CleanRoom.Calculus.PreparedRoutePhysicalJetLimits
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.RegimeNear
import Hilbert16.CleanRoom.RoomNear
import Hilbert16.CleanRoom.StrictSegment
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.EliminationCharts.FullReplayJets
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.EliminationCharts.TaylorDerivatives
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Uniform prepared jet estimates on the actual ordinary segments -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula Hilbert16.LocalElimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {B : PacketRegimeWitness C}
  {Q : RealPacketField Tag F n b} {f : Space (n+k) → ℝ}

/-- The selected positive derivative core gives one limiting value for
all regimes of the same original context. This value is chosen before
varying the ordinary input or taking a cofinal subsequence.
Source: `04-calculus.tex:197–205,356–402,561–605`; `05-elimination.tex:741–772`. -/
theorem selected_independent_jet_common_limit (law : ComplexDatumLaw Q.core)
    (cut : PacketRestriction C Q.core) (read : EqOn Q.value f Q.core.realDomain) (pos : Q.Positive)
    (word : List (Fin (n+k))) :
    ∃ c : ℝ, ∀ W : PacketRegimeWitness C,
      Tendsto (fun a => ambientJet word f (W.point a)) atTop (𝓝 c) := by
  obtain ⟨R, Rlaw, Rcut, Rvalue, Rpos, _⟩ := exists_selected_independent_jet law cut read pos word
  obtain ⟨L⟩ := limit_of_positive R Rlaw Rpos
  exact ⟨L.value b, fun W => OrdinaryPacketLimit.tendsto_of_frozen (A := W) L Rcut Rvalue
    W.point id strictMono_id W.ordinary_converges (fun _ => rfl)⟩

/-- The common word limit survives tracking of the actual selected free
inputs in the old real product. The bound is first read on the original
context of that derivative calculation.
Source: `04-calculus.tex:561–586`; `05-elimination.tex:741–772`. -/
theorem tendsto_of_common_prepared_limit {g : Space (n+k) → ℝ} {c : ℝ}
    (limit : ∀ W : PacketRegimeWitness C, Tendsto (fun a => g (W.point a)) atTop (𝓝 c))
    (x : ℕ → Space (n+k)) (s : ℕ → ℕ) (track : Tracks B.point b x s)
    (inside : ∀ᶠ a in atTop, x a ∈ C.realDomain) : Tendsto (fun a => g (x a)) atTop (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr, room⟩ := ordinary_free_box B (fun y => dist (g y) c < ε)
    (fun W => (limit W).eventually (ball_mem_nhds c hε)) 1
  have near (j : Fin n) : ∀ᶠ a in atTop, dist (x a (Fin.castAdd k j)) (b j) < r :=
    (tendsto_pi_nhds.mp track.2.1 j).eventually (ball_mem_nhds (b j) hr)
  filter_upwards [inside, track.1.eventually room, Filter.eventually_all.mpr near, track.2.2 1 one_pos]
    with a inRoom uniform ord free
  exact uniform _ inRoom ord (fun j => (free j).le)

/-- The finite coordinate words of the selected positive operand bound
both the directional and the full derivatives on the ordinary segment.
The bound is fixed before the choice of these tracking sequences.
Source: `04-calculus.tex:197–205,356–402,561–605`; `05-elimination.tex:741–772`. -/
theorem selected_positive_uniform_segment {R : RealPacketField Tag F n b} {B : PacketRegimeWitness R.core}
    (law : ComplexDatumLaw Q.core)
    (cut : PacketRestriction R.core Q.core) (read : EqOn Q.value f Q.core.realDomain) (pos : Q.Positive)
    (tail : List (Fin (n+k))) (order : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ (x y : ℕ → Space (n+k)) (s : ℕ → ℕ),
      Tracks B.point b x s → (∀ᶠ a in atTop, x a ∈ R.core.realDomain) →
      (∀ᶠ a in atTop, y a ∈ frozenSlice id x a) →
      Tendsto (fun a => y a-x a) atTop (𝓝 0) →
      ∀ᶠ a in atTop, ∀ z ∈ segment ℝ (x a) (y a),
        z ∈ Q.core.realDomain ∧ AnalyticAt ℝ (ambientJet tail f) z ∧
        (∀ word : List (Fin (n+k)), word.length ≤ order → |ambientJet word (ambientJet tail f) z| ≤ M) ∧
        (∀ q ≤ order, ‖iteratedFDeriv ℝ q (ambientJet tail f) z‖ ≤ M) := by
  classical
  let I := Σ q : Fin (order+1), Fin q.val → Fin (n+k)
  let jet (i : I) := ambientJet (List.ofFn i.2) (ambientJet tail f)
  have allLimits (i : I) : ∃ c : ℝ, ∀ W : PacketRegimeWitness R.core,
      Tendsto (fun a => jet i (W.point a)) atTop (𝓝 c) := by
    simpa only [jet, ambientJet_append] using
      selected_independent_jet_common_limit law cut read pos (List.ofFn i.2 ++ tail)
  choose c limit using allLimits
  let K : ℝ := ∑ i : I, (|c i| + 1) + 1
  have hK : 0 < K := by
    have nonneg : 0 ≤ ∑ i : I, (|c i| + 1) := Finset.sum_nonneg fun i _ => by positivity
    unfold K
    linarith
  have each (W : PacketRegimeWitness R.core) (i : I) : ∀ᶠ a in atTop, |jet i (W.point a)| ≤ K := by
    have close := (limit i W).norm.eventually (gt_mem_nhds (lt_add_one ‖c i‖))
    have pays : |c i| + 1 ≤ K :=
      (Finset.single_le_sum (f := fun i : I => |c i| + 1)
        (fun j _ => by positivity) (Finset.mem_univ i)).trans (le_add_of_nonneg_right zero_le_one)
    exact close.mono fun a ha => (by simpa only [Real.norm_eq_abs] using ha.le :
      |jet i (W.point a)| ≤ |c i| + 1).trans pays
  obtain ⟨r, hr, uniform⟩ := ordinary_free_box B (fun x => ∀ i : I, |jet i x| ≤ K)
    (fun W => Filter.eventually_all.mpr (each W)) 1
  obtain ⟨r₁, hr₁, domain⟩ := room_of_restriction cut B 1
  let d : ℝ := ((n+k : ℕ) : ℝ) + 1
  have hd : 1 ≤ d := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have dPower : 1 ≤ d ^ order := one_le_pow₀ hd
  have K_le : K ≤ d ^ order * K := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right dPower hK.le
  refine ⟨d ^ order * K, by positivity, ?_⟩
  intro x y s track inside free near
  let slots : Fin 1 → RealPacketField Tag F n b := fun _ => R
  filter_upwards [track.segment_near (Y := slots) inside free near hr,
    track.segment_near (Y := slots) inside free near hr₁,
    track.1.eventually uniform, track.1.eventually domain] with a first second limits domains z hz
  obtain ⟨inContext, close, commonFree⟩ := second z hz
  have dom := domains z inContext close commonFree
  have an : AnalyticAt ℝ f z := by
    apply (Q.analytic z dom).congr
    filter_upwards [Q.core.realDomain_open.mem_nhds dom] with w hw
    exact read hw
  have derivativeAnalytic := analyticAt_ambientJet an tail
  have words (word : List (Fin (n+k))) (le : word.length ≤ order) :
      |ambientJet word (ambientJet tail f) z| ≤ K := by
    have bound := limits z inContext (first z hz).2.1 commonFree ⟨⟨word.length, by omega⟩, word.get⟩
    simpa only [jet, List.ofFn_get] using bound
  refine ⟨dom, derivativeAnalytic, fun word le => (words word le).trans K_le, ?_⟩
  intro q hq
  refine (norm_iteratedFDeriv_le_words derivativeAnalytic q K hK.le
    (fun word size => words word (size.le.trans hq))).trans ?_
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (Nat.cast_nonneg (n+k)) (le_add_of_nonneg_right zero_le_one) q).trans
      (pow_le_pow_right₀ hd hq)) hK.le

#print axioms selected_independent_jet_common_limit
#print axioms tendsto_of_common_prepared_limit
#print axioms selected_positive_uniform_segment

end Hilbert16.CleanRoom.Route
