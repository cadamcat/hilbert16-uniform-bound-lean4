import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SeparationResults
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNormalizedWords
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReadLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Calculus.ZeroTargets
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PositiveWords
import Hilbert16.CleanRoom.RegimeNear
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TargetNormalization
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.Retest.PrefixSupport
/-! # Formal zero identities through all independent words -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.LocalElimination Hilbert16.FlagSequences
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

/-- Formal vanishing gives a full real zero germ at the ordinary
samples, including an open set in the free directions. Use bounded
free displacements on the actual product of the selected operand.
Source: `03-separation.tex:222–227`, `04-calculus.tex:1090–1105`. -/
theorem ordinary_germs_of_array_zero (P : RealPacketField T F n b)
    (A : PacketRegimeWitness P.core) (zero : P.core.tree.array.IsZero) :
    ∀ᶠ t in 𝓝 b, ∀ᶠ a in atTop,
      P.value =ᶠ[𝓝 (Fin.append t (packetFreeInput (A.point a)))] (fun _ => 0) := by
  obtain ⟨request, _, test⟩ := realZeroSeparation P.data zero (PacketRequest.nonempty m n k b).some
  have vanish (W : PacketRegimeWitness P.core) : ∀ᶠ a in atTop, P.value (W.point a) = 0 := by
    apply packetRegime_eventually_of_targets W request (fun x => P.value x = 0)
    intro targets
    filter_upwards [test targets] with a ha
    rw [Target.actual (P := P) targets] at ha
    exact Complex.ofReal_eq_zero.mp ha
  obtain ⟨r, hr, room⟩ := ordinary_free_box A (fun x => P.value x = 0) vanish 1
  filter_upwards [ball_mem_nhds b hr, P.core.ordinaryDomain_open.mem_nhds P.core.ordinary_contains]
    with t ht inside
  filter_upwards [room] with a chosen
  let x := Fin.append t (packetFreeInput (A.point a))
  have ok : x ∈ P.core.realDomain := by
    apply (P.core.real_domain_product _).mpr
    simp only [x, packetFreeInput, Fin.append_left, Fin.append_right]
    exact ⟨inside, ((P.core.real_domain_product _).mp (A.admissible a)).2⟩
  have ord : ∀ᶠ y in 𝓝 x, ∀ j, dist (y (Fin.castAdd k j)) (b j) < r := by
    apply eventually_all.mpr
    intro j
    have near : x (Fin.castAdd k j) ∈ ball (b j) r := by
      simp only [x, Fin.append_left]
      exact mem_ball.mpr ((dist_le_pi_dist t b j).trans_lt (mem_ball.mp ht))
    have moved := ((continuous_apply (Fin.castAdd k j)).tendsto x).eventually
      (isOpen_ball.mem_nhds near)
    exact moved.mono fun _ hy => mem_ball.mp hy
  filter_upwards [P.core.realDomain_open.mem_nhds ok, ord, ball_mem_nhds x one_pos] with y hy ho near
  apply chosen y hy ho
  intro i
  have le := (dist_le_pi_dist y x (Fin.natAdd n i)).trans (mem_ball.mp near).le
  simpa only [Real.dist_eq, x, packetFreeInput, Fin.append_right] using le

private theorem word_zero_germ {N : ℕ} {f : Space N → ℝ} {x : Space N}
    (h : f =ᶠ[𝓝 x] fun _ => 0) (w : List (Fin N)) :
    ambientJet w f =ᶠ[𝓝 x] fun _ => 0 := by
  induction w with
  | nil => exact h
  | cons i rest ih =>
    filter_upwards [ih.eventually_nhds] with z hz
    change fderiv ℝ (ambientJet rest f) z (Pi.single i 1) = 0
    change ambientJet rest f =ᶠ[𝓝 z] (fun _ => 0) at hz
    rw [hz.fderiv_eq, fderiv_const_apply]
    rfl

namespace PacketFormula.ScheduledPreparedState.Reading

variable {Y : Fin (d + 1) → RealPacketField T F n b} {B : PacketRegimeWitness (Y 0).core}
  {v : Space (n + k) → ℝ}

def resultRegime (U : Reading Y B v) : PacketRegimeWitness (U.next.fields U.slot).core :=
  packetRestriction_regime_tail (U.next.ready.2.2.1 U.slot) U.next.regime 0
    (fun a => (U.next.ready.2.2.2 U.slot).symm.subset (U.next.regime.admissible a))

theorem resultRegime_point (U : Reading Y B v) (a : ℕ) :
    U.resultRegime.point a = B.point (a + U.next.skipped) := U.next.anchors a

/-- Two arbitrary formula restrictions have the same samples after
skipping their two initial segments in either order. The real zero
germ of the first gives formal vanishing of every derivative on the
second. Source: `04-calculus.tex:1090–1105,1121–1133`. -/
theorem zero_word (U : Reading Y B v) (zero : (U.next.fields U.slot).core.tree.array.IsZero)
    (w : List (Fin (n + k))) {u : Space (n + k) → ℝ} (eq : u = ambientJet w v) (W : Reading Y B u) :
    (W.next.fields W.slot).core.tree.array.IsZero := by
  subst u
  let Q := U.next.fields U.slot
  let R := W.next.fields W.slot
  let s := fun a : ℕ => a + U.next.skipped
  let t := fun a : ℕ => a + W.next.skipped
  have hs : StrictMono s := fun _ _ h => Nat.add_lt_add_right h _
  have ht : StrictMono t := fun _ _ h => Nat.add_lt_add_right h _
  have points (a : ℕ) : W.resultRegime.point (s a) = U.resultRegime.point (t a) := by
    rw [resultRegime_point, resultRegime_point, show s a + W.next.skipped = t a + U.next.skipped from
      Nat.add_right_comm a _ _]
  apply array_zero_of_ordinary_samples R (reindex W.resultRegime s hs)
  filter_upwards [ordinary_germs_of_array_zero Q U.resultRegime zero,
    Q.core.ordinaryDomain_open.mem_nhds Q.core.ordinary_contains,
    R.core.ordinaryDomain_open.mem_nhds R.core.ordinary_contains] with z vanish old new
  filter_upwards [ht.tendsto_atTop.eventually vanish] with a germ
  let x := Fin.append z (packetFreeInput (W.resultRegime.point (s a)))
  have hy : x ∈ R.core.realDomain := by
    apply (R.core.real_domain_product _).mpr
    simp only [x, packetFreeInput, Fin.append_left, Fin.append_right]
    exact ⟨new, ((R.core.real_domain_product _).mp (W.resultRegime.admissible _)).2⟩
  have hx : x ∈ Q.core.realDomain := by
    apply (Q.core.real_domain_product _).mpr
    simp only [x, points, packetFreeInput, Fin.append_left, Fin.append_right]
    exact ⟨old, ((Q.core.real_domain_product _).mp (U.resultRegime.admissible _)).2⟩
  have here : Q.value =ᶠ[𝓝 x] (fun _ => 0) := by
    unfold x
    rw [points]
    exact germ
  have read : v =ᶠ[𝓝 x] Q.value := by
    filter_upwards [Q.core.realDomain_open.mem_nhds hx] with y hy
    exact (U.value_on_result hy).symm
  exact (W.value_on_result hy).trans (word_zero_germ (read.trans here) w).self_of_nhds

end PacketFormula.ScheduledPreparedState.Reading

namespace ScheduledPreparedRetention

variable {source : RootCertificate P A}
  {E D : ScheduledPreparedEndpoint source} {p : ScheduledPreparedRetention E D}
  {sub : ℕ → ℕ} {compare : Fin (E.d + 1) → Prop}

/-- Retest an arbitrary formal identity represented by a vanishing
formula. Every mixed derivative of the retested identity has zero
full signed arrays, including any inserted directions.
Source: `04-calculus.tex:1090–1105,1121–1137`. -/
theorem SameStage.zero_words (same : p.SameStage sub compare)
    (formation : Route.ScheduledPreparedFormationOn source)
    (f : PacketFormula (E.d + 1) E.n E.m E.k) (ok : Stage.wellFormed E.slots E.anchors f)
    (U : ScheduledPreparedState.Reading E.slots E.anchors (value E.slots f))
    (zero : (U.next.fields U.slot).core.tree.array.IsZero)
    (w : List (Fin (D.n + D.k)))
    (W : ScheduledPreparedState.Reading D.slots D.anchors (value D.slots ((p.raise f).jet w))) :
    (W.next.fields W.slot).core.tree.array.IsZero := by
  obtain ⟨V⟩ := formation (ScheduledPreparedRawStack.start D.chain) _ (same.admissible f ok)
  have matched := same.read_leading formation f _ rfl ok U V (fun side ν _ => zero side ν)
  exact V.zero_word (matched.vanishing.mpr zero) w ((p.raise f).jet_eval w _ _) W

end ScheduledPreparedRetention

#print axioms ordinary_germs_of_array_zero
#print axioms PacketFormula.ScheduledPreparedState.Reading.zero_word
#print axioms ScheduledPreparedRetention.SameStage.zero_words

end Hilbert16.CleanRoom
