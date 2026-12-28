import Hilbert16.AnalyticOperations.LiftedRepresentatives
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.TupleJetBounds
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
import Hilbert16.PacketCalculus.Pending.OrdinaryCoefficientJetBound
import Hilbert16.Retest.FormalArray
/-! # Actual terminal evaluations on common ordinary coefficient rooms -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial Set Filter Metric
open scoped Topology BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- On its original representative room and ordinary coefficient room,
every terminal raw jet is the jet of that same ordinary coefficient. -/
theorem terminal_raw_jet_eq (sign : Bool) (ν : Space m)
    (r : (C.raw sign (PacketLabel.leaf m ν)).Representative)
    {x : ComplexSpace (n + k)}
    (hx : x ∈ (C.raw sign (PacketLabel.leaf m ν)).domain r)
    (ho : ordinaryProjection x ∈ (C.coefficient sign ν).domain)
    (word : List (ComplexDerivativeSlot (n + k))) :
    complexIndependentJet word ((C.raw sign (PacketLabel.leaf m ν)).value r) x =
      complexIndependentJet word
        (fun y => (C.coefficient sign ν).value (ordinaryProjection y)) x := by
  have heq : (C.raw sign (PacketLabel.leaf m ν)).value r =ᶠ[𝓝 x]
      (fun y => (C.coefficient sign ν).value (ordinaryProjection y)) := by
    filter_upwards [((C.raw sign (PacketLabel.leaf m ν)).domain_open r).mem_nhds hx,
      (((C.coefficient sign ν).domain_open.preimage
        (ordinaryProjectionCLM n k).continuous).mem_nhds ho)] with y hyr hyo
    exact C.terminal_identity sign ν r y hyr hyo
  exact (complexIndependentJet_eventuallyEq heq word).self_of_nhds

/-- Terminal evaluation jets agree with the original ordinary coefficient
at the original independent input point, for every derivative word. -/
theorem terminal_evaluation_jet_eq {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C T) (sign : Bool) (ν : Space m)
    {z : ℂ} (hz : z ∈ E.domain sign (PacketLabel.leaf m ν))
    (ho : T.ordinary.value z ∈ (C.coefficient sign ν).domain)
    (word : List (ComplexDerivativeSlot (n + k))) :
    (E.raw sign (PacketLabel.leaf m ν)).jet word z =
      complexIndependentJet word
        (fun y => (C.coefficient sign ν).value (ordinaryProjection y)) (T.input z) := by
  obtain ⟨r⟩ := (E.raw sign (PacketLabel.leaf m ν)).sample_representative hz
  rw [evaluation_jet_at_representative (E.raw sign (PacketLabel.leaf m ν)) hz r word]
  apply terminal_raw_jet_eq sign ν r.representative r.contains
  have hproj : ordinaryProjection (T.input z) = T.ordinary.value z := by
    funext j
    simp [ordinaryProjection, ordinaryProjectionCLM, PacketTest.input]
  rwa [hproj]

/-- On a fixed compact ordinary set, any finite set of terminal leaves
and independent derivative words has one positive coefficient-jet bound. -/
theorem finite_terminal_jet_bounds_on {ι : Type} [Fintype ι]
    (cores : ι → PacketCore Tag F n b) (leaves : Finset (Bool × Space m))
    (words : Finset (List (ComplexDerivativeSlot (n + k))))
    {K : Set (ComplexSpace n)} (hK : IsCompact K)
    (hdom : ∀ i sign ν, (sign, ν) ∈ leaves → K ⊆ ((cores i).coefficient sign ν).domain) :
    ∃ M : ℝ, 0 < M ∧
      ∀ i sign ν, (sign, ν) ∈ leaves → ∀ word ∈ words,
        ∀ x : ComplexSpace (n + k),
          ordinaryProjection x ∈ K →
          ‖complexIndependentJet word
            (fun y => ((cores i).coefficient sign ν).value (ordinaryProjection y)) x‖ ≤ M := by
  classical
  let J : ι → ↥leaves → ↥words → ℝ := fun i l w =>
    max 1 (ordinaryCoefficient_jet_bounded (k := k)
      ((cores i).coefficient l.val.1 l.val.2) hK
      (hdom i _ _ l.property) w.val).choose
  have hJ : ∀ i l w, 0 ≤ J i l w := fun i l w =>
    zero_le_one.trans (le_max_left _ _)
  let M : ℝ := 1 + ∑ i : ι, ∑ l : ↥leaves, ∑ w : ↥words, J i l w
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨M, hM, ?_⟩
  intro i sign ν hl word hw x hx
  let l : ↥leaves := ⟨(sign, ν), hl⟩
  let w : ↥words := ⟨word, hw⟩
  have hbound := (ordinaryCoefficient_jet_bounded (k := k)
    ((cores i).coefficient sign ν) hK
    (hdom i _ _ l.property) word).choose_spec x hx
  have hsingle : J i l w ≤ ∑ i : ι, ∑ l : ↥leaves, ∑ w : ↥words, J i l w := by
    exact (Finset.single_le_sum (fun w _ => hJ i l w) (Finset.mem_univ w)).trans
      ((Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun w _ => hJ i l w)
        (Finset.mem_univ l)).trans
      (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun l _ =>
        Finset.sum_nonneg fun w _ => hJ i l w) (Finset.mem_univ i)))
  exact (hbound.trans (le_max_right _ _)).trans
    (hsingle.trans (le_add_of_nonneg_left zero_le_one))

/-- A finite set of original leaves and derivative words has one compact
complex ordinary ball and one positive bound, common to every input. -/
theorem exists_finite_terminal_jet_bounds {ι : Type} [Fintype ι]
    (cores : ι → PacketCore Tag F n b)
    (leaves : Finset (Bool × Space m))
    (words : Finset (List (ComplexDerivativeSlot (n + k)))) :
    ∃ radius M : ℝ, 0 < radius ∧ 0 < M ∧
      (∀ i sign ν, (sign, ν) ∈ leaves →
        closedBall (fun j => (b j : ℂ)) radius ⊆ ((cores i).coefficient sign ν).domain) ∧
      ∀ i sign ν, (sign, ν) ∈ leaves → ∀ word ∈ words,
        ∀ x : ComplexSpace (n + k),
          ordinaryProjection x ∈ closedBall (fun j => (b j : ℂ)) radius →
          ‖complexIndependentJet word
            (fun y => ((cores i).coefficient sign ν).value (ordinaryProjection y)) x‖ ≤ M := by
  classical
  let z₀ : ComplexSpace n := fun j => (b j : ℂ)
  let U : Set (ComplexSpace n) := ⋂ i : ι, ⋂ l : ↥leaves,
    ((cores i).coefficient l.val.1 l.val.2).domain
  have hU : IsOpen U := isOpen_iInter_of_finite fun i =>
    isOpen_iInter_of_finite fun l => ((cores i).coefficient l.val.1 l.val.2).domain_open
  have hz₀ : z₀ ∈ U := mem_iInter.mpr fun i => mem_iInter.mpr fun l =>
    ((cores i).coefficient l.val.1 l.val.2).contains_germ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  let radius := ε / 2
  have hradius : 0 < radius := by dsimp [radius]; positivity
  have hsub : closedBall z₀ radius ⊆ U := by
    intro x hx
    exact hball (mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hx)
      (by dsimp [radius]; linarith)))
  have hdom : ∀ i sign ν, (sign, ν) ∈ leaves →
      closedBall z₀ radius ⊆ ((cores i).coefficient sign ν).domain := by
    intro i sign ν hleaf x hx
    exact mem_iInter.mp (mem_iInter.mp (hsub hx) i) ⟨(sign, ν), hleaf⟩
  obtain ⟨M, hM, hbound⟩ :=
    finite_terminal_jet_bounds_on cores leaves words (isCompact_closedBall z₀ radius) hdom
  exact ⟨radius, M, hradius, hM, hdom, hbound⟩

end Hilbert16.AnalyticOperations
