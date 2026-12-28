import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayUnique
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Independence of the extra ordinary argument at a fixed transverse value -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledTransverseInput

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest

variable {w : Fin (E.d+1)} {extra : ℕ} (X : ScheduledTransverseInput E D w extra)

private theorem monomial_read {x : Space (D.n+D.k)} (μ : FlagExponent E.m)
    (read : ∀ j, D.field.scale x (X.node j) = E.field.scale (X.input x) j) :
    D.field.monomial (raiseExponent X.node μ) x = E.field.monomial μ (X.input x) := by
  simp only [RealPacketField.monomial, raiseExponent, exponentCoordinates_ofCoordinates,
    extendScaleCoefficient_sum]
  exact congrArg (fun t : ℝ => Real.exp (-t)) (Finset.sum_congr rfl fun j _ =>
    congrArg (exponentCoordinates E.m μ j * ·) (read j))

/-- With the old independent entries and the exposed transverse
coordinate fixed, the passive parameter has no effect on the
physical point or on the monomial evaluated there.
Source: `05-elimination.tex:233–245,345–352,765–781`. -/
theorem invariant_extra (uncut : E.NoCut) (regular : ScheduledTransverse E w)
    (μ : FlagExponent E.m) (j : Fin D.n) (early : j.val < extra) :
    ∀ᶠ x in D.sourceFilter, ∀ᶠ v in 𝓝 (x,x),
      (∀ a, v.1 (Fin.natAdd D.n a) = x (Fin.natAdd D.n a)) →
      (∀ a, a ≠ Fin.castAdd D.k j → v.1 a = v.2 a) →
      X.input v.1 = X.input v.2 ∧
        D.field.monomial (raiseExponent X.node μ) v.1 = D.field.monomial (raiseExponent X.node μ) v.2 := by
  obtain ⟨r, hr, room⟩ := regular.unique_on_balls uncut
  obtain ⟨δ, pos, on⟩ := X.maps _ hr
  have within : ∀ᶠ x in D.sourceFilter, ∀ᶠ v in 𝓝 (x,x),
      (∀ a, v.1 (Fin.natAdd D.n a) = x (Fin.natAdd D.n a)) →
      (∀ a, a ≠ Fin.castAdd D.k j → v.1 a = v.2 a) →
      ∃ b, X.input v.1 ∈ E.sourceBall r b ∧ X.input v.2 ∈ E.sourceBall r b ∧
        (∀ y ∈ E.sourceBall r b, ∀ z ∈ E.sourceBall r b,
          (∀ i : Fin E.n, i.val + 1 < E.n → y (Fin.castAdd E.k i) = z (Fin.castAdd E.k i)) →
          (∀ i : Fin E.k, y (Fin.natAdd E.n i) = z (Fin.natAdd E.n i)) →
          (E.slots w).value y = (E.slots w).value z → y = z) := by
    refine D.source_eventually.mpr ⟨δ, pos, ?_⟩
    filter_upwards [on, X.strict.tendsto_atTop.eventually room] with a maps ok x hx
    have close := isOpen_ball.mem_nhds hx.1
    filter_upwards [prod_mem_nhds close close] with v hv fixed same
    have free (i : Fin D.k) : v.1 (Fin.natAdd D.n i) = v.2 (Fin.natAdd D.n i) := by
      apply same
      simp only [Ne, Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd]
      omega
    exact ⟨_, maps ⟨hv.1, fun i => (fixed _).trans (hx.2 i)⟩,
      maps ⟨hv.2, fun i => (free _).symm.trans ((fixed _).trans (hx.2 i))⟩, ok⟩
  filter_upwards [within, X.uncut.source_inside, X.reads] with x pair hx read
  have inside : ∀ᶠ y in 𝓝 x, y ∈ D.field.core.realDomain := D.field.core.realDomain_open.mem_nhds hx
  have lmap : Tendsto Prod.fst (𝓝 (x,x)) (𝓝 x) := continuous_fst.tendsto _
  have rmap : Tendsto Prod.snd (𝓝 (x,x)) (𝓝 x) := continuous_snd.tendsto _
  have left := lmap.eventually (inside.and read)
  have right := rmap.eventually (inside.and read)
  filter_upwards [pair, left, right] with v points l h fixed same
  obtain ⟨b, hv, hw, unique⟩ := points fixed same
  have eq : X.input v.1 = X.input v.2 := by
    refine unique _ hv _ hw ?_ ?_ ?_
    · intro i small
      let k : Fin D.n := ⟨extra+i.val, by rw [X.size]; omega⟩
      rw [X.ordinary _ l.1 i k small rfl, X.ordinary _ h.1 i k small rfl]
      exact same _ (fun e => by have : extra+i.val = j.val := congrArg Fin.val e; omega)
    · intro i
      rw [X.free_input _ l.1, X.free_input _ h.1]
      apply same
      simp only [Ne, Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd]
      omega
    · rw [← l.2.1 w, ← h.2.1 w, X.coordinate _ l.1, X.coordinate _ h.1]
      apply same
      have size := X.size
      have last := X.last
      obtain ⟨_, _, i, _⟩ := regular
      have lt := i.isLt
      intro e
      have : X.axis.val = j.val := congrArg Fin.val (Fin.castAdd_inj.mp e)
      omega
  exact ⟨eq, (X.monomial_read μ l.2.2.1).trans
    ((congrArg (E.field.monomial μ) eq).trans (X.monomial_read μ h.2.2.1).symm)⟩

#print axioms invariant_extra

end Hilbert16.CleanRoom.Route.ScheduledTransverseInput
