import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Axis
import Hilbert16.CleanRoom.Calculus.PreparedRouteFrozenLimit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAffineDirection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledLeadingDivision
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledMoveProducts
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRegularGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Direction
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Choosing the direction of a scheduled normalization -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- The inner order is the first nonzero homogeneous Taylor order of
the actual leading germ of the distinguished slot.
Source: `05-elimination.tex:687–724,790–816`. -/
def ScheduledLeadingOrder (E : ScheduledPreparedEndpoint source) (r : ℕ) : Prop :=
  ∃ (nonzero : ¬ (E.slots 0).core.tree.array.IsZero) (g : Space E.n → ℝ)
    (an : AnalyticAt ℝ g E.b),
    0 < r ∧
    (∀ side, ((E.slots 0).core.tree.array side).coeff (first_paired_exponent _ nonzero).choose =
      realCoefficientGerm g an) ∧
    (∀ p < r, ∀ v, iteratedFDeriv ℝ p g E.b (fun _ => v) = 0) ∧
    ∃ v, iteratedFDeriv ℝ r g E.b (fun _ => v) ≠ 0

/-- On an exact prepared history the actual leading division of the
formation premise determines the first nonzero homogeneous Taylor order.
Source: `04-calculus.tex:223–264,561–586`, `05-elimination.tex:687–718`. -/
theorem ScheduledPreparedFormationOn.leadingOrder (formation : ScheduledPreparedFormationOn source)
    (E : ScheduledPreparedEndpoint source) (hit : E.chain.Through)
    (rootZero : ∀ a, P.value (A.point a) = 0)
    (nonzero : ¬ (E.slots 0).core.tree.array.IsZero) : ∃ r, ScheduledLeadingOrder E r := by
  let ν := (first_paired_exponent (E.slots 0).core nonzero).choose
  have first : FirstPairedExponent (E.slots 0).core ν := (first_paired_exponent _ nonzero).choose_spec
  obtain ⟨read, positive, coefficient⟩ := ScheduledPreparedFormationOn.leading_read formation E 0 ν first
  obtain ⟨L⟩ := read.ordinary_limit positive
  have both (sign : Bool) : ((E.slots 0).core.tree.array sign).coeff ν =
      realCoefficientGerm L.value L.analytic_at :=
    (coefficient sign).symm.trans (L.zero_coefficient sign)
  obtain ⟨sign, hsign⟩ := first.1
  have germ : realCoefficientGerm L.value L.analytic_at ≠ 0 := fun h => hsign ((both sign).trans h)
  have zero := E.chain.zero_on_anchors hit rootZero
  have center : L.value E.b = 0 := by
    have convergence := OrdinaryPacketLimit.tendsto_of_frozen (A := E.anchors) L
      read.restriction read.value_on_result E.anchors.point id strictMono_id
      E.anchors.ordinary_converges (fun _ => rfl)
    apply tendsto_nhds_unique convergence
    exact tendsto_const_nhds.congr fun a => by simp [value, PacketFormula.eval, zero a]
  obtain ⟨j, v, _, lower, top⟩ := first_direction L.analytic_at germ center
  exact ⟨j+1, nonzero, L.value, L.analytic_at, Nat.succ_pos _, both,
    fun p hp => lower p (Nat.le_of_lt_succ hp), v, top⟩

#print axioms ScheduledPreparedFormationOn.leadingOrder

end Hilbert16.CleanRoom.Route

namespace Hilbert16.CleanRoom.PacketFormula

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

namespace ScheduledPreparedState.Reading

/-- The prepared store records the actual leading factorization on
its own product room. Source: `04-calculus.tex:223–264,623–652`,
`05-elimination.tex:687–705`. -/
theorem stored_leading_factor {ν : Retest.FlagExponent m}
    (read : Reading Y B
      (PacketFormula.value Y (.mul (.base 0) (.monomial (-exponentCoordinates m ν)))))
    (x : Space (n + k)) (hx : x ∈ (read.stored 0).core.realDomain) :
    (read.stored 0).value x = (Y 0).monomial ν x * (read.stored (Fin.last (d + 1))).value x := by
  have inside := hx
  rw [read.stored_zero] at inside
  rw [read.storedMap.actual_pullback x hx, read.stored_last, read.value inside]
  change (Y 0).value x =
    (Y 0).monomial ν x * PacketFormula.value Y (.mul (.base 0) (.monomial (-exponentCoordinates m ν))) x
  simp only [PacketFormula.value, PacketFormula.eval, RealPacketField.monomial]
  rw [mul_left_comm, ← Real.exp_add]
  simp [Finset.sum_neg_distrib]

end ScheduledPreparedState.Reading
end Hilbert16.CleanRoom.PacketFormula

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T Tag : Type} {m₀ n₀ k₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {b : Space (n + 1)} {P : RealPacketField T F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) b} {B : PacketRegimeWitness (Y 0).core}

/-- The actual leading normalization and affine move make the selected
nonzero direction the last coordinate. The stored normalized scalar
still vanishes at the exact hits and has the calculated Taylor order.
Source: `05-elimination.tex:687–724`. -/
theorem scheduled_normalized_last_direction_with_scale
    (H : ScheduledPreparedChain source free Y B) (through : H.Through) (graph : H.endpoint.GraphRecipe)
    (rootZero : ∀ a, P.value (A.point a) = 0)
    (formation : ScheduledPreparedFormationOn source)
    (p : ℕ) (order : ScheduledLeadingOrder H.endpoint p) :
    let c : Space (n + 1) := Fin.append (0 : Space n) (0 : Space 1)
    ∃ (Z : Fin (d + 1 + 1) → RealPacketField Tag F (n + 1) c)
      (D : PacketRegimeWitness (Z 0).core)
      (J : ScheduledPreparedChain source free Z D)
      (g : Space (n + 1) → ℝ) (an : AnalyticAt ℝ g c) (factor : Space ((n + 1) + k) → ℝ),
      J.Through ∧ J.endpoint.GraphRecipe ∧ J.initial = H.initial ∧
      (H.endpoint.NoCut → J.endpoint.NoCut) ∧
      (∀ a, (Z (Fin.last (d + 1))).value (D.point a) = 0) ∧
      (∀ side, ((Z (Fin.last (d + 1))).core.tree.array side).coeff 0 = realCoefficientGerm g an) ∧
      (∀ q < p, iteratedFDeriv ℝ q g c (fun _ => Pi.single (Fin.last n) 1) = 0) ∧
      (iteratedFDeriv ℝ p g c (fun _ => Pi.single (Fin.last n) 1) ≠ 0) ∧
      (∀ x ∈ (Z 0).core.realDomain, (Z 0).value x = factor x * (Z (Fin.last (d + 1))).value x) ∧
      ∃ α : Space m, ∀ x ∈ (Z 0).core.realDomain,
        (Z (Fin.last (d + 1))).value x = (Z 0).value x * Real.exp (∑ j, α j * (Z 0).scale x j) := by
  dsimp only
  let c : Space (n + 1) := Fin.append (0 : Space n) (0 : Space 1)
  have cZero : c = 0 := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp [c]
    · simp [c]
  change ∃ (nonzero : ¬ (Y 0).core.tree.array.IsZero) (g : Space (n + 1) → ℝ)
    (an : AnalyticAt ℝ g b), 0 < p ∧
    (∀ side, ((Y 0).core.tree.array side).coeff (first_paired_exponent _ nonzero).choose =
      realCoefficientGerm g an) ∧
    (∀ j < p, ∀ v, iteratedFDeriv ℝ j g b (fun _ => v) = 0) ∧
    ∃ v, iteratedFDeriv ℝ p g b (fun _ => v) ≠ 0 at order
  obtain ⟨nonzero, g, an, positive, coeff, lower, v, top⟩ := order
  have vne : v ≠ 0 := by
    intro same
    subst v
    exact top (ContinuousMultilinearMap.map_coord_zero _ (⟨0, positive⟩ : Fin p) rfl)
  obtain ⟨L, sends⟩ := last_axis v vne
  let ν := (first_paired_exponent (Y 0).core nonzero).choose
  have first : FirstPairedExponent (Y 0).core ν := (first_paired_exponent _ nonzero).choose_spec
  let f : PacketFormula (d + 1) (n + 1) m k :=
    .mul (.base 0) (.monomial (-exponentCoordinates m ν))
  have normalized : ∃ read : ScheduledPreparedState.Reading Y B (value Y f),
      (read.next.fields read.slot).Positive ∧
      ∀ sign, ((read.next.fields read.slot).core.tree.array sign).coeff 0 = ((Y 0).core.tree.array sign).coeff ν :=
    ScheduledPreparedFormationOn.leading_read formation H.endpoint 0 ν first
  obtain ⟨read, readPositive, exactCoeff⟩ := normalized
  have valid : Stage.wellFormed Y B f := ⟨trivial, trivial⟩
  let I := H.absorb f valid read readPositive
  have hitI : I.Through := H.through_absorb f valid read readPositive through
  let turn := Move.ScheduledPreparedMove.affine_of_record (B := read.storedMap.anchors) (c := c) L
    I.rawReady.2.2.1 I.rawReady.2.2.2 (I.recorded.affine L)
  let J := I.move (.affine b c L) turn
  have hitJ : J.Through := I.through_affine _ L turn hitI
  let i := Fin.last (d + 1)
  have storedCoeff (side : Bool) : ((read.stored i).core.tree.array side).coeff 0 = realCoefficientGerm g an := by
    dsimp only [i]
    rw [read.stored_last]
    exact (exactCoeff side).trans (coeff side)
  obtain ⟨movedAn, movedCoeff⟩ := Move.ScheduledPreparedMove.affine_germ L turn i an storedCoeff
  let ψ := affineOrdinaryMap b c L
  have diagonal (q : ℕ) : iteratedFDeriv ℝ q (g ∘ ψ) c (fun _ => Pi.single (Fin.last n) 1) =
      iteratedFDeriv ℝ q g b (fun _ => v) := by
    calc
      _ = ambientJet (List.replicate q (Fin.last n)) (g ∘ affineOrdinaryMap b c L) c :=
        (repeated_jet movedAn (Fin.last n) q).symm
      _ = _ := by rw [cZero, affine_diagonal an L, sends]
  let factor := (Y 0).monomial ν ∘ (Move.affine b c L).input k
  have relationship := turn.factorization i ((Y 0).monomial ν) read.stored_leading_factor
  have zeros (a : ℕ) : (turn.slots i).value (turn.regime.point a) = 0 := by
    have zero := J.zero_on_anchors hitJ rootZero a
    change (turn.slots 0).value (turn.regime.point a) = 0 at zero
    rw [relationship _ (turn.regime.admissible a), mul_eq_zero] at zero
    exact zero.resolve_left (Real.exp_pos _).ne'
  let M := read.storedMap.toRealPacketMap.comp (turn.scalarMap 0)
  let α := extendScaleCoefficient M.oldNode (exponentCoordinates m ν)
  have factorAt (x : Space ((n + 1) + k)) (hx : x ∈ (turn.slots 0).core.realDomain) :
      factor x = Real.exp (-(∑ j, α j * (turn.slots 0).scale x j)) := by
    rw [show (∑ j, α j * (turn.slots 0).scale x j) =
        ∑ j, exponentCoordinates m ν j * (Y 0).scale (M.map x) j from by
      dsimp only [α]
      rw [extendScaleCoefficient_sum]
      simp only [M.current_scale x hx]]
    rfl
  have roomNormalized (x : Space ((n + 1) + k)) (hx : x ∈ (turn.slots 0).core.realDomain) :
      (turn.slots i).value x = (turn.slots 0).value x * Real.exp (∑ j, α j * (turn.slots 0).scale x j) := by
    rw [relationship x hx]
    change (turn.slots i).value x = factor x * (turn.slots i).value x * Real.exp _
    rw [factorAt x hx, Real.exp_neg]
    field_simp [Real.exp_ne_zero]
  have noCut (h : H.endpoint.NoCut) : J.endpoint.NoCut := by
    simp only [J, I, ScheduledPreparedEndpoint.NoCut, ScheduledPreparedEndpoint.path,
      ScheduledPreparedChain.endpoint, ScheduledPreparedChain.path, ScheduledPreparedPosition.allSteps_append]
    exact ⟨⟨h, True.intro⟩, True.intro⟩
  exact ⟨turn.slots, turn.regime, J, g ∘ ψ, movedAn, factor, hitJ,
    I.graphRecipe_affine c L turn (H.graphRecipe_absorb f valid read readPositive graph), rfl, noCut, zeros, movedCoeff,
    fun j hj => (diagonal j).trans (lower j hj v), (diagonal p).trans_ne top, relationship, α, roomNormalized⟩

#print axioms scheduled_normalized_last_direction_with_scale

end Hilbert16.CleanRoom.Route
