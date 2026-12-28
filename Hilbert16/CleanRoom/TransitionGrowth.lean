import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CleanedTransitionIdentity
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.ChildGrowth
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.GrowthRequest
import Hilbert16.CleanRoom.LastGrowth
import Hilbert16.CleanRoom.LetterRoom
import Hilbert16.CleanRoom.PaidSamples
import Hilbert16.CleanRoom.PlannedLetters
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SideDemand
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.PacketCalculus.OutputEstimates
/-! # A common differentiated growth bound at any owning transition -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.RawStack

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K d s : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : RawStack source Y B)
  {fs : Fin s → PacketFormula (d+1) N M K} {f : ComplexSpace s → ℂ}
  {U : Set (ComplexSpace s)}
  (ok : ∀ i, (H.packet (fs i)).isSome) (adm : Stage.wellFormed Y B (.analytic s f U fs))

open Hilbert16.PacketCalculus Hilbert16.AnalyticOperations

variable (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i))
  (Q : Fin s → PacketRequest M N K c)
  {R : PacketRequest M N K c} {r : ℕ}

theorem growth_child_paid (η : ℝ)
    (t : PacketTest G N c (H.sideDemand ok adm laws Q R r η))
    (u : TransitionRequest M) (hu : u ∈ R.transitions)
    {z : ℂ} (fringe : z ∈ (t.geometry.room u.sign u.band).fringe)
    (_zero : u.prefixValues = 0) (i : Fin s) (a : ℝ) (ha : a ∈ H.growthChildren ok adm laws Q u i) :
    Refinement.Paid t u.sign (PacketLabel.child u.band 0 a) z :=
  .inr ⟨_,H.growthRequest_fringe ok adm laws Q r u hu i a ha,rfl,rfl,rfl,
    .inr (.inl ⟨rfl,rfl⟩),fringe⟩

/-- For each transition choose the ordinary radius before
the family. The finite loss and prior growth bounds pay the
side weight. At the final band one uses the ordinary germs.
Source: `04-calculus.tex:95–109,128–134,288–313,632–652`. -/
theorem transition_growth (r : ℕ) (u : TransitionRequest M)
    (zero : u.prefixValues = 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {R : PacketRequest M N K c}, u ∈ R.transitions → ∀ η : ℝ, 0 < η →
    ∀ {ι : Type} (tests : ControlledPacketTests G c (H.sideDemand ok adm laws Q R r η) ι)
      (args : ∀ i q, PacketEvaluation (H.cutArgument ok adm i) (tests.test q))
      (_bounds : ∀ i, DifferentiatedPacketBounds tests (args i)),
      (∀ i, PacketLabelGrowth tests (args i) (H.growthRequest ok adm laws Q R r)
        (H.growthCost ok adm laws Q R r i)) →
      ∃ B : ℝ, 1 ≤ B ∧ ∃ far : RateThreshold M,
        (∀ e ∈ far.comparisons, ∃ t ∈ tests.threshold.comparisons, e.1 = t.1) ∧
        ∀ i q a, a ∈ H.growthChildren ok adm laws Q u i →
          ∀ w : List (ComplexDerivativeSlot (N+K)), w.length ≤ r → ∀ z,
            z ∈ ((tests.test q).geometry.room u.sign u.band).fringe →
            (tests.test q).ordinary.value z ∈ closedBall (fun i => (c i : ℂ)) ρ →
            (tests.test q).InWindow far z.re →
            ‖weightedRawChildJet (args i q) u.sign u.band 0 a w z‖ ≤
              B * Real.exp (-(a-η) * (((tests.test q).geometry.determination
                u.sign u.band).scale u.band z).re) := by
  by_cases next : u.band.val + 1 < M
  · refine ⟨1,one_pos,?_⟩
    intro R hu η pos ι tests args bounds growth
    obtain ⟨B,hB,far,listed,est⟩ :=
      H.positive_child_growth ok adm laws Q pos tests args bounds growth u hu next
    exact ⟨B,hB,far,listed,fun i q a ha w hw z hz _ => est i q a ha w hw z hz⟩
  have last : u.band.val + 1 = M := by omega
  obtain ⟨ρ,positive,solve⟩ := Calculation.last_growth (H.analyticTuple ok adm laws)
    u.sign u.band last (H.growthChildren ok adm laws Q u) r
  refine ⟨ρ,positive,?_⟩
  intro R hu η pos ι tests args bounds _
  obtain ⟨B,hB,far,listed,est⟩ := solve tests args bounds (H.sideDemand_order ok adm laws Q R r η) η pos
  let domains := (List.finRange s).flatMap fun i => (bounds i).threshold.comparisons
  let both : RateThreshold M := ⟨far.comparisons ++ domains⟩
  refine ⟨B,hB,both,?_,?_⟩
  · intro e he
    rcases List.mem_append.mp he with first | dom
    · exact listed e first
    · obtain ⟨i,_,hit⟩ := List.mem_flatMap.mp dom
      exact (bounds i).threshold_expressions e hit
  intro i q a ha w hw z hz room time
  have pay := H.growth_child_paid ok adm laws Q η (tests.test q) u hu hz zero i a ha
  have cover := (bounds i).coverage q z
    ⟨time.1,fun e he => time.2 e (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨i,List.mem_finRange i,he⟩))⟩
  exact est i q a ha w hw z hz (pay.domain _ (args i q) cover) room
    (fun e he => time.2 e (List.mem_append_left _ he))

#print axioms growth_child_paid
#print axioms transition_growth

end Hilbert16.CleanRoom.RawStack
