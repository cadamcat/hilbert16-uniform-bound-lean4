import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.PositiveWords
import Hilbert16.CleanRoom.RealJetBounds
import Hilbert16.CleanRoom.RegimeNear
import Hilbert16.CleanRoom.ReverseValue
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Unit
import Hilbert16.EliminationCharts.FullReplayJets
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Jets of positive operands at displaced free inputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)
  (f : PacketFormula (d + 1) N M K) (ok : (H.packet f).isSome)
  (pos : ((H.packet f).get ok).Positive)

include ok pos in
/-- Along every regime of the stage, each independent jet of a positive
operand is eventually bounded by one constant.
Source: `04-calculus.tex:197–205,356–402,561–605`. -/
theorem jet_eventually_bounded (word : List (Fin (N+K))) :
    ∃ D : ℝ, 0 < D ∧ ∀ W : PacketRegimeWitness (Y 0).core,
      ∀ᶠ j in atTop, |ambientJet word (H.value f) (W.point j)| ≤ D := by
  let Q := H.jetField f ok word
  obtain ⟨law, positive, cut, value, _⟩ := H.positive_jet_field f ok pos word
  obtain ⟨lim⟩ := limit_of_positive Q law positive
  let z := Germ.value ((Q.core.tree.array true).coeff 0 : Germ (𝓝 c) ℂ)
  refine ⟨‖z‖ + 1, by positivity, fun W => ?_⟩
  have conv := limit_at_anchors (P := Y 0) (A := W) cut lim true
  filter_upwards [packetRestriction_eventually_mem_regime cut W
      (PacketRequest.nonempty M N K c).some,
      conv.norm.eventually (gt_mem_nhds (lt_add_one ‖z‖))] with j hj hq
  rw [← value hj, ← Real.norm_eq_abs, ← Complex.norm_real]
  exact le_of_lt hq

include ok pos in
/-- All jets through a fixed order are bounded on a fixed ordinary ball,
at every point of the room whose free inputs lie within a fixed distance
of those of the anchor. Source: `04-calculus.tex:197–205,561–605`,
`05-elimination.tex:96–98,264–281,452–474,495–506`. -/
theorem words_near (order : ℕ) (E : ℝ) :
    ∃ r D : ℝ, 0 < r ∧ 0 < D ∧ ∀ᶠ a in atTop, ∀ y ∈ ((H.packet f).get ok).core.realDomain,
      (∀ j, dist (y (Fin.castAdd K j)) (c j) < r) →
      (∀ i, |y (Fin.natAdd N i) - B.point a (Fin.natAdd N i)| ≤ E) →
      ∀ w : List (Fin (N+K)), w.length ≤ order → |ambientJet w (H.value f) y| ≤ D := by
  classical
  let I := Σ l : Fin (order+1), Fin l.val → Fin (N+K)
  let v := fun i : I => ambientJet (List.ofFn i.2) (H.value f)
  choose D hD bound using fun i : I => H.jet_eventually_bounded f ok pos (List.ofFn i.2)
  have sum0 : 0 ≤ ∑ i, D i := Finset.sum_nonneg fun i _ => (hD i).le
  have each : ∀ i, D i ≤ ∑ i, D i + 1 := fun i =>
    (Finset.single_le_sum (f := D) (fun j _ => (hD j).le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right zero_le_one)
  have sub := (H.packet_result f (Option.some_get ok).symm).1
  obtain ⟨r, hr, box⟩ := ordinary_free_box B
    (fun y => y ∈ ((H.packet f).get ok).core.realDomain → ∀ i : I, |v i y| ≤ ∑ i, D i + 1)
    (fun W => by
      filter_upwards [Filter.eventually_all.mpr (fun i => bound i W)] with q hq _ i
      exact (hq i).trans (each i)) E
  refine ⟨r, ∑ i, D i + 1, hr, by linarith, ?_⟩
  filter_upwards [box] with a ha y hy near₁ near₂ w hw
  have hit := ha y (sub.real_subset hy) near₁ near₂ hy ⟨⟨w.length, by omega⟩, w.get⟩
  simpa only [v, List.ofFn_get] using hit

include ok pos in
/-- The iterated derivatives through a fixed order of a positive operand
are bounded at the room points with displaced free inputs. -/
theorem jets_near (order : ℕ) (E : ℝ) :
    ∃ r D : ℝ, 0 < r ∧ 0 < D ∧ ∀ᶠ a in atTop, ∀ y ∈ ((H.packet f).get ok).core.realDomain,
      (∀ j, dist (y (Fin.castAdd K j)) (c j) < r) →
      (∀ i, |y (Fin.natAdd N i) - B.point a (Fin.natAdd N i)| ≤ E) →
      ∀ j ≤ order, ‖iteratedFDeriv ℝ j (H.value f) y‖ ≤ D := by
  obtain ⟨r, C, hr, hC, all⟩ := H.words_near f ok pos order E
  let p := ((N+K : ℕ) : ℝ) + 1
  have large : 1 ≤ p := le_add_of_nonneg_left (Nat.cast_nonneg _)
  refine ⟨r, p ^ order * C, hr, by positivity, ?_⟩
  filter_upwards [all] with a ha y hy near₁ near₂ j hj
  apply (norm_iteratedFDeriv_le_words (H.analytic_on_room f ok _ hy) j C hC.le
    (fun w h => ha y hy near₁ near₂ w (h.le.trans hj))).trans
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (Nat.cast_nonneg (N+K)) (le_add_of_nonneg_right zero_le_one) j).trans
      (pow_le_pow_right₀ large hj)) hC.le

#print axioms jet_eventually_bounded
#print axioms words_near
#print axioms jets_near

end Hilbert16.CleanRoom.StageHistory
