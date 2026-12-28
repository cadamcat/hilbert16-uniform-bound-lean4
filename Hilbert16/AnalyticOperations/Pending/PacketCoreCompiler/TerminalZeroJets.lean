import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.OrdinaryCoefficientComplex
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.TerminalInputJets
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.Retest.FormalArray
/-! # Vanishing terminal jets on finite complex ordinary restrictions -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial Set Filter Metric
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The actual ordinary coefficient domain cut by local complex vanishing. -/
def terminalCoefficientZeroRoom (C : PacketCore Tag F n b) (sign : Bool) (ν : Space m) :
    Set (ComplexSpace n) :=
  interior ((C.coefficient sign ν).domain ∩ {w | (C.coefficient sign ν).value w = 0})

theorem terminalCoefficientZeroRoom_open (C : PacketCore Tag F n b)
    (sign : Bool) (ν : Space m) : IsOpen (terminalCoefficientZeroRoom C sign ν) :=
  isOpen_interior

/-- A zero coefficient germ gives a genuine complex ordinary zero room. -/
theorem terminalCoefficientZeroRoom_contains (C : PacketCore Tag F n b)
    (sign : Bool) (ν : Space m)
    (hc : (C.tree.array sign).coeff (exponentOfCoordinates m ν) = 0) :
    (fun j => (b j : ℂ)) ∈ terminalCoefficientZeroRoom C sign ν := by
  apply mem_interior_iff_mem_nhds.mpr
  exact Filter.Eventually.and ((C.coefficient sign ν).domain_open.mem_nhds
    (C.coefficient sign ν).contains_germ)
    (ordinaryCoefficient_complex_zero_of_germ_zero (C.coefficient sign ν) hc)

theorem terminalCoefficientZeroRoom_spec (C : PacketCore Tag F n b)
    (sign : Bool) (ν : Space m) {w : ComplexSpace n}
    (hw : w ∈ terminalCoefficientZeroRoom C sign ν) :
    w ∈ (C.coefficient sign ν).domain ∧ (C.coefficient sign ν).value w = 0 :=
  interior_subset (s := (C.coefficient sign ν).domain ∩
    {y | (C.coefficient sign ν).value y = 0}) hw

/-- Every original terminal raw representative has zero ambient jets
where its original room meets the complex ordinary zero room. -/
theorem terminal_raw_jet_zero_on_room (C : PacketCore Tag F n b)
    (sign : Bool) (ν : Space m)
    (r : (C.raw sign (PacketLabel.leaf m ν)).Representative)
    {x : ComplexSpace (n + k)} (hx : x ∈ (C.raw sign (PacketLabel.leaf m ν)).domain r)
    (ho : ordinaryProjection x ∈ terminalCoefficientZeroRoom C sign ν)
    (word : List (ComplexDerivativeSlot (n + k))) :
    complexIndependentJet word ((C.raw sign (PacketLabel.leaf m ν)).value r) x = 0 := by
  rw [terminal_raw_jet_eq sign ν r hx (terminalCoefficientZeroRoom_spec C sign ν ho).1 word]
  have heq : (fun y => (C.coefficient sign ν).value (ordinaryProjection y))
      =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [((terminalCoefficientZeroRoom_open C sign ν).preimage
      (ordinaryProjectionCLM n k).continuous).mem_nhds ho] with y hy
    exact (terminalCoefficientZeroRoom_spec C sign ν hy).2
  rw [(complexIndependentJet_eventuallyEq heq word).self_of_nhds]
  by_cases hw : word = []
  · subst word
    rfl
  · exact complexIndependentJet_const word 0 x hw

/-- A fixed finite request has one positive closed ordinary ball. Every
zero coefficient germ in that request kills ALL jets of ALL original raw
representatives on their original rooms, before any test is selected. -/
theorem exists_finite_terminal_zero_jet_ball {ι : Type} [Fintype ι]
    (cores : ι → PacketCore Tag F n b) (leaves : Finset (Bool × Space m)) :
    ∃ radius : ℝ, 0 < radius ∧
      (∀ i sign ν, (sign, ν) ∈ leaves →
        closedBall (fun j => (b j : ℂ)) radius ⊆ ((cores i).coefficient sign ν).domain) ∧
      ∀ i sign ν, (sign, ν) ∈ leaves →
        ((cores i).tree.array sign).coeff (exponentOfCoordinates m ν) = 0 →
        ∀ (r : ((cores i).raw sign (PacketLabel.leaf m ν)).Representative)
          (x : ComplexSpace (n + k)),
          x ∈ ((cores i).raw sign (PacketLabel.leaf m ν)).domain r →
          ordinaryProjection x ∈ closedBall (fun j => (b j : ℂ)) radius →
          ∀ word, complexIndependentJet word
            (((cores i).raw sign (PacketLabel.leaf m ν)).value r) x = 0 := by
  classical
  let U : Set (ComplexSpace n) := ⋂ i : ι, ⋂ l : ↥leaves,
    if ((cores i).tree.array l.val.1).coeff (exponentOfCoordinates m l.val.2) = 0 then
      terminalCoefficientZeroRoom (cores i) l.val.1 l.val.2
    else ((cores i).coefficient l.val.1 l.val.2).domain
  have hU : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro l
    split_ifs
    · exact terminalCoefficientZeroRoom_open (cores i) l.val.1 l.val.2
    · exact ((cores i).coefficient l.val.1 l.val.2).domain_open
  have hb : (fun j => (b j : ℂ)) ∈ U := by
    apply mem_iInter.mpr
    intro i
    apply mem_iInter.mpr
    intro l
    split_ifs with hc
    · exact terminalCoefficientZeroRoom_contains (cores i) l.val.1 l.val.2 hc
    · exact ((cores i).coefficient l.val.1 l.val.2).contains_germ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU _ hb
  have hsub : closedBall (fun j => (b j : ℂ)) (ε / 2) ⊆ U := by
    intro w hw
    exact hball (mem_ball.mpr ((mem_closedBall.mp hw).trans_lt (by linarith)))
  refine ⟨ε / 2, half_pos hε, ?_, ?_⟩
  · intro i sign ν hl w hw
    have hm := mem_iInter.mp (mem_iInter.mp (hsub hw) i) (⟨(sign, ν), hl⟩ : ↥leaves)
    by_cases hc : ((cores i).tree.array sign).coeff (exponentOfCoordinates m ν) = 0
    · simp only [hc, ite_true] at hm
      exact (terminalCoefficientZeroRoom_spec (cores i) sign ν hm).1
    · simpa only [hc, ite_false] using hm
  · intro i sign ν hl hc r x hx ho word
    have hm := mem_iInter.mp (mem_iInter.mp (hsub ho) i) (⟨(sign, ν), hl⟩ : ↥leaves)
    simp only [hc, ite_true] at hm
    exact terminal_raw_jet_zero_on_room (cores i) sign ν r hx hm word

/-- The same finite ball kills every original terminal evaluation jet;
the original evaluation domain remains required. -/
theorem exists_finite_terminal_zero_evaluation_ball {ι : Type} [Fintype ι]
    (cores : ι → PacketCore Tag F n b) (leaves : Finset (Bool × Space m)) :
    ∃ radius : ℝ, 0 < radius ∧
      ∀ i sign ν, (sign, ν) ∈ leaves →
        ((cores i).tree.array sign).coeff (exponentOfCoordinates m ν) = 0 →
        ∀ {Q : PacketRequest m n k b} {T : PacketTest F n b Q}
          (E : PacketEvaluation (cores i) T) (z : ℂ),
          z ∈ E.domain sign (PacketLabel.leaf m ν) →
          T.ordinary.value z ∈ closedBall (fun j => (b j : ℂ)) radius →
          ∀ word, (E.raw sign (PacketLabel.leaf m ν)).jet word z = 0 := by
  obtain ⟨radius, hradius, _, hjet⟩ := exists_finite_terminal_zero_jet_ball cores leaves
  refine ⟨radius, hradius, ?_⟩
  intro i sign ν hl hc Q T E z hz ho word
  obtain ⟨r⟩ := (E.raw sign (PacketLabel.leaf m ν)).sample_representative hz
  rw [evaluation_jet_at_representative (E.raw sign (PacketLabel.leaf m ν)) hz r word]
  apply hjet i sign ν hl hc r.representative (T.input z) r.contains
  have hproj : ordinaryProjection (T.input z) = T.ordinary.value z := by
    funext j
    simp [ordinaryProjection, ordinaryProjectionCLM, PacketTest.input]
  rwa [hproj]

end Hilbert16.AnalyticOperations
