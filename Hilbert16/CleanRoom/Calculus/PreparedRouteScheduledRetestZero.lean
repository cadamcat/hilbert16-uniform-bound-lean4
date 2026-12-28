import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SeparationResults
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.LeadingTargets
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ZeroTargets
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RegimeNear
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.TargetNormalization
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Formal vanishing from the ordinary samples of a retest -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

/-- Detect formal vanishing on one regime by varying the ordinary
input in a neighborhood of its limit. The start of the vanishing
tail may depend on the input.
Source: `03-separation.tex:222–253,1128–1209`; `04-calculus.tex:561–586`. -/
theorem array_zero_of_ordinary_samples (P : RealPacketField T F n b)
    (A : PacketRegimeWitness P.core)
    (zero : ∀ᶠ t in 𝓝 b, ∀ᶠ a in atTop, P.value (Fin.append t (packetFreeInput (A.point a))) = 0) :
    P.core.tree.array.IsZero := by
  by_contra nonzero
  obtain ⟨ν, ⟨side, first⟩, _, paired, compare⟩ := realLeadingSeparation P.data nonzero
  have atTrue : (P.core.tree.array true).coeff ν ≠ 0 := by
    cases side with
    | false => simpa only [paired] using first
    | true => exact first
  obtain ⟨R, _, _, convergence⟩ := compare (PacketRequest.nonempty m n k b).some
  apply atTrue
  apply Subtype.ext
  let ref := P.core.coefficient true (exponentCoordinates m ν)
  have coeff : ((fun t : Space n => ref.value (fun j => (t j : ℂ))) : Germ (𝓝 b) ℂ) =
      ((P.core.tree.array true).coeff ν).val :=
    ref.coefficient_germ.trans (by rw [exponentOfCoordinates_coordinates])
  rw [← coeff]
  apply Germ.coe_eq.mpr
  filter_upwards [Target.nearby P.core A R, zero] with t near vanishes
  obtain ⟨s, strict, Q, points⟩ := near
  let z := ref.value (fun j => (t j : ℂ))
  have fixed (a : ℕ) : Q.coefficientValue ν a = z := by
    simp only [PacketTargets.coefficientValue, points, Fin.append_left, z, ref]
  have limit : Tendsto (fun _ : ℕ => -z) atTop (𝓝 (0 : ℂ)) := by
    refine (convergence Q).congr' ?_
    filter_upwards [strict.tendsto_atTop.eventually vanishes] with a ha
    rw [fixed, Target.normalized (P := P), points, ha, mul_zero, Complex.ofReal_zero, zero_sub]
  exact neg_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds limit)

/-- A zero expansion vanishes on the free samples of any given regime
throughout an ordinary neighborhood.
Source: `03-separation.tex:222–227`; `05-elimination.tex:96–98,687–690`. -/
theorem ordinary_samples_of_array_zero (P : RealPacketField T F n b)
    (A : PacketRegimeWitness P.core) (zero : P.core.tree.array.IsZero) :
    ∀ᶠ t in 𝓝 b, ∀ᶠ a in atTop, P.value (Fin.append t (packetFreeInput (A.point a))) = 0 := by
  obtain ⟨request, _, test⟩ := realZeroSeparation P.data zero (PacketRequest.nonempty m n k b).some
  have vanish (W : PacketRegimeWitness P.core) : ∀ᶠ a in atTop, P.value (W.point a) = 0 := by
    apply packetRegime_eventually_of_targets W request (fun x => P.value x = 0)
    intro targets
    filter_upwards [test targets] with a ha
    rw [Target.actual (P := P) targets] at ha
    exact Complex.ofReal_eq_zero.mp ha
  obtain ⟨r, hr, room⟩ := ordinary_free_box A (fun x => P.value x = 0) vanish 0
  filter_upwards [ball_mem_nhds b hr, P.core.ordinaryDomain_open.mem_nhds P.core.ordinary_contains] with t ht inside
  filter_upwards [room] with a chosen
  apply chosen
  · apply (P.core.real_domain_product _).mpr
    simp only [packetFreeInput, Fin.append_left, Fin.append_right]
    exact ⟨inside, ((P.core.real_domain_product _).mp (A.admissible a)).2⟩
  · intro j
    rw [Fin.append_left]
    exact (dist_le_pi_dist t b j).trans_lt (mem_ball.mp ht)
  · intro i
    simp [packetFreeInput]

#print axioms array_zero_of_ordinary_samples
#print axioms ordinary_samples_of_array_zero

variable {source : RootCertificate P A} {E D : ScheduledPreparedEndpoint source}
  {p : ScheduledPreparedRetention E D}

def ScheduledPreparedEndpoint.slotRegime (E : ScheduledPreparedEndpoint source)
    (i : Fin (E.d + 1)) : PacketRegimeWitness (E.slots i).core :=
  packetRestriction_regime_tail (E.chain.rawReady.2.2.1 i) E.anchors 0
    (fun a => (E.chain.rawReady.2.2.2 i).symm.subset (E.anchors.admissible a))

namespace ScheduledPreparedRetention

variable (p : ScheduledPreparedRetention E D)

/-- Leave the added coordinates at the new ordinary base. -/
def fillOrdinary (t : Space E.n) : Space D.n := Function.extend p.ordinary t D.b

theorem fillOrdinary_project (t : Space E.n) : p.fillOrdinary t ∘ p.ordinary = t :=
  funext (p.ordinary.injective.extend_apply t D.b)

theorem fillOrdinary_tendsto : Tendsto p.fillOrdinary (𝓝 E.b) (𝓝 D.b) := by
  apply tendsto_pi_nhds.mpr
  intro j
  by_cases hj : ∃ l, p.ordinary l = j
  · obtain ⟨l, rfl⟩ := hj
    have eq : (fun t => p.fillOrdinary t (p.ordinary l)) = fun t => t l :=
      funext fun t => congrFun (p.fillOrdinary_project t) l
    rw [eq, p.base]
    exact (continuous_apply l).tendsto _
  · have eq : (fun t => p.fillOrdinary t j) = fun _ => D.b j :=
      funext fun t => Function.extend_apply' (f := p.ordinary) t D.b j hj
    rw [eq]
    exact tendsto_const_nhds

/-- Pullback of ordinary coefficient germs reflects equality.
Source: `04-calculus.tex:1107–1137`. -/
theorem coefficientPullback_injective : Function.Injective p.coefficientPullback := by
  intro x y heq
  let π := coordinateSelector (𝕜 := ℝ) p.ordinary
  have tends : Tendsto π (𝓝 D.b) (𝓝 E.b) :=
    (show π D.b = E.b from funext p.base) ▸ π.continuous.tendsto D.b
  have h := congrArg Subtype.val heq
  change x.val.compTendsto π tends = y.val.compTendsto π tends at h
  obtain ⟨f, hf, _⟩ := x.property
  obtain ⟨g, hg, _⟩ := y.property
  rw [← hf, ← hg, Germ.coe_compTendsto, Germ.coe_compTendsto] at h
  apply Subtype.ext
  rw [← hf, ← hg]
  apply Germ.coe_eq.mpr
  filter_upwards [p.fillOrdinary_tendsto.eventually (Germ.coe_eq.mp h)] with t ht
  change f (p.fillOrdinary t ∘ p.ordinary) = g (p.fillOrdinary t ∘ p.ordinary) at ht
  rwa [p.fillOrdinary_project] at ht

#print axioms coefficientPullback_injective

end ScheduledPreparedRetention

/-- The retested field has zero expansion exactly when the original
field does. Recover the old germ by fixing every new ordinary parameter
at its base. No coefficient comparison is assumed here.
Source: `04-calculus.tex:1090–1105,1121–1137`; `05-elimination.tex:687–690`. -/
theorem ScheduledPreparedRetention.SameStage.array_zero_iff {sub : ℕ → ℕ}
    {compare : Fin (E.d + 1) → Prop} (same : p.SameStage sub compare) (i : Fin (E.d + 1)) :
    (D.slots (p.slot i)).core.tree.array.IsZero ↔ (E.slots i).core.tree.array.IsZero := by
  classical
  obtain ⟨r, hr, read⟩ := same.matched_ordinary_samples (.base i)
  have samples : ∀ᶠ t in 𝓝 D.b, ∀ᶠ a in atTop,
      (D.slots (p.slot i)).value (Fin.append t (packetFreeInput (D.anchors.point a))) =
      (E.slots i).value (Fin.append (t ∘ p.ordinary) (packetFreeInput (E.anchors.point (sub a)))) := by
    filter_upwards [ball_mem_nhds D.b hr] with t ht
    exact read.mono fun a h => h t ht
  constructor
  · intro zero
    apply array_zero_of_ordinary_samples (E.slots i) (reindex (E.slotRegime i) sub same.strict)
    have vanish := ordinary_samples_of_array_zero (D.slots (p.slot i)) (D.slotRegime (p.slot i)) zero
    filter_upwards [p.fillOrdinary_tendsto.eventually samples, p.fillOrdinary_tendsto.eventually vanish] with t agree vanishes
    rw [p.fillOrdinary_project] at agree
    filter_upwards [agree, vanishes] with a hv hz
    exact hv.symm.trans hz
  · intro zero
    apply array_zero_of_ordinary_samples (D.slots (p.slot i)) (D.slotRegime (p.slot i))
    have tends : Tendsto (fun t : Space D.n => t ∘ p.ordinary) (𝓝 D.b) (𝓝 E.b) := by
      apply tendsto_pi_nhds.mpr
      intro j
      rw [← p.base j]
      exact (continuous_apply (p.ordinary j)).tendsto _
    have vanish := ordinary_samples_of_array_zero (E.slots i) (E.slotRegime i) zero
    filter_upwards [samples, tends.eventually vanish] with t agree vanishes
    filter_upwards [agree, same.strict.tendsto_atTop.eventually vanishes] with a hv hz
    exact hv.trans hz

#print axioms ScheduledPreparedRetention.SameStage.array_zero_iff

end Hilbert16.CleanRoom
