import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CleanedTransitions
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticGrowth
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNarrowing
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwningParts
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
/-! # The weighted children of a member on the owning fringe

A child of a band, weighted by `W_j ^ c`, loses at most twice a rate `η` of its exponent `c` where its jets grow at
most like `exp (η Re Z_(j,j))`: the weight jets lose at most `η` past one threshold of the family
(`SourceAlgebra.transitionWeightJet_family_small_loss`), and the convolution over the splits of a word adds the two
losses (`PositiveAnalytic.weighted_children_of_narrowed`). The child jets grow that slowly on the admitted fringe where
the child is demanded, the side weight is at least `2K/η` and the own scale exceeds `2K/η` times the closeness of the next
band's determination plus its entering cost, `K` the growth constant of the member
(`PositiveAnalytic.narrowed_children_of_growth`, from `PositiveAnalytic.child_raw_loss_on_fringe`).
Source: `04-calculus.tex:141–158,291–306`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem norm_list_sum_le' {α : Type} (l : List α) (f : α → ℂ) :
    ‖(l.map f).sum‖ ≤ (l.map fun x => ‖f x‖).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

private theorem list_sum_le' {α : Type} (l : List α) (f g : α → ℝ) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x (List.mem_cons_self ..)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem list_sum_mul' {α : Type} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map fun x => f x * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

variable {K : PacketCore Tag F n b} {O : PacketRequest m n k b} {ι : Type} {fam : ControlledPacketTests F b O ι}
  {E : ∀ q, PacketEvaluation K (fam.test q)}

/-- **Weighted children from narrowed children.** Where the jets of the children `c ∈ P` of a prefix grow at most like
`Kn exp (η Re Z_(j,j))` on the admitted fringe past `Hn`, the weighted children lose at most `2η` of their exponents
along every requested word, past one threshold in the expressions of the family. -/
theorem weighted_children_of_narrowed (Bd : DifferentiatedPacketBounds fam E) (sign : Bool) (j : Fin m)
    (α : Space j.val) (P : Finset ℝ) {η : ℝ} (hη : 0 < η) {Kn : ℝ} (hKn : 0 ≤ Kn) {Hn : RateThreshold m}
    (hHn : ∀ e ∈ Hn.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1)
    (narrowed : ∀ q, ∀ c ∈ P, ∀ z ∈ (fam.test q).admittedRegion Hn sign j .fringe, ∀ word ∈ O.derivatives,
      ‖((E q).raw sign (PacketLabel.child j α c)).jet word z‖ ≤
        Kn * Real.exp (η * (((fam.test q).geometry.determination sign j).scale j z).re)) :
    ∃ (Mc : ℝ) (Hw : RateThreshold m), 0 ≤ Mc ∧ (∀ e ∈ Hw.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      ∀ q, ∀ c ∈ P, ∀ z ∈ (fam.test q).admittedRegion Bd.threshold sign j .fringe, Hw.Ready (fam.test q).path z.re →
        ∀ w ∈ O.derivatives,
          ‖((wordSplits w).map fun qp => transitionWeightJet (E q) sign j c qp.1 z *
            ((E q).raw sign (PacketLabel.child j α c)).jet qp.2 z).sum‖ ≤
              Mc * Real.exp (-(c - 2 * η) * (((fam.test q).geometry.determination sign j).scale j z).re) := by
  classical
  obtain ⟨Bw, _, weight⟩ := SourceAlgebra.transitionWeightJet_family_small_loss Bd η hη
  let Hl := SourceAlgebra.transitionWeightLossThreshold fam η
  let Hw : RateThreshold m := ⟨Hn.comparisons ++ Hl.comparisons⟩
  let Mc : ℝ := Kn * ∑ w ∈ O.derivatives, ∑ c ∈ P, Cleanup.deletedWeightFactor F j w c Bw
  have hsum0 : 0 ≤ ∑ w ∈ O.derivatives, ∑ c ∈ P, Cleanup.deletedWeightFactor F j w c Bw :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Cleanup.deletedWeightFactor_nonneg _ _ _ _ _
  refine ⟨Mc, Hw, mul_nonneg hKn hsum0, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact hHn e h1
    · exact SourceAlgebra.transitionWeightLossThreshold_expressions fam η e h2
  intro q c hc z hz hr w hw
  have rN : Hn.Ready (fam.test q).path z.re := fun e he => hr e (List.mem_append_left _ he)
  have rL : Hl.Ready (fam.test q).path z.re := fun e he => hr e (List.mem_append_right _ he)
  have hzN : z ∈ (fam.test q).admittedRegion Hn sign j .fringe := ⟨hz.1, hz.2.1, rN⟩
  have fringe' : z ∈ ((fam.test q).geometry.room sign j).fringe := hz.1
  have below : z ∈ ((fam.test q).geometry.room sign j).belowSide :=
    ((fam.test q).geometry.room sign j).fringe_subset_belowSide fringe'
  set X := (((fam.test q).geometry.determination sign j).scale j z).re with hX
  have term : ∀ qp ∈ wordSplits w,
      ‖transitionWeightJet (E q) sign j c qp.1 z * ((E q).raw sign (PacketLabel.child j α c)).jet qp.2 z‖ ≤
        SourceAlgebra.transitionWeightJetFactor F j qp.1 c Bw (((m : ℝ) + 1) * Real.exp 1) *
          (Kn * Real.exp (-(c - 2 * η) * X)) := by
    intro qp hqp
    have hsub := wordSplits_sublist w qp hqp
    have w₁ : qp.1 ∈ O.derivatives := O.derivatives_sublist w hw qp.1 hsub.1
    have w₂ : qp.2 ∈ O.derivatives := O.derivatives_sublist w hw qp.2 hsub.2
    have hwj := weight q sign j c qp.1 w₁ z below hz.2.2 rL
    have hcj := narrowed q c hc z hzN qp.2 w₂
    have hf := SourceAlgebra.transitionWeightJetFactor_nonneg F j qp.1 c Bw (((m : ℝ) + 1) * Real.exp 1)
    rw [norm_mul]
    calc _ ≤ (SourceAlgebra.transitionWeightJetFactor F j qp.1 c Bw (((m : ℝ) + 1) * Real.exp 1) *
            Real.exp (-(c - η) * X)) * (Kn * Real.exp (η * X)) :=
          mul_le_mul hwj hcj (norm_nonneg _) (mul_nonneg hf (Real.exp_nonneg _))
      _ = SourceAlgebra.transitionWeightJetFactor F j qp.1 c Bw (((m : ℝ) + 1) * Real.exp 1) *
            (Kn * (Real.exp (-(c - η) * X) * Real.exp (η * X))) := by ring
      _ = _ := by
          rw [← Real.exp_add, show -(c - η) * X + η * X = -(c - 2 * η) * X by ring]
  have hfac : Cleanup.deletedWeightFactor F j w c Bw ≤
      ∑ w ∈ O.derivatives, ∑ c ∈ P, Cleanup.deletedWeightFactor F j w c Bw := by
    have h1 : Cleanup.deletedWeightFactor F j w c Bw ≤ ∑ c ∈ P, Cleanup.deletedWeightFactor F j w c Bw :=
      Finset.single_le_sum (f := fun c => Cleanup.deletedWeightFactor F j w c Bw)
        (fun _ _ => Cleanup.deletedWeightFactor_nonneg _ _ _ _ _) hc
    exact h1.trans (Finset.single_le_sum (f := fun w => ∑ c ∈ P, Cleanup.deletedWeightFactor F j w c Bw)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Cleanup.deletedWeightFactor_nonneg _ _ _ _ _) hw)
  calc _ ≤ ((wordSplits w).map fun qp =>
          ‖transitionWeightJet (E q) sign j c qp.1 z * ((E q).raw sign (PacketLabel.child j α c)).jet qp.2 z‖).sum :=
        norm_list_sum_le' _ _
    _ ≤ ((wordSplits w).map fun qp =>
          SourceAlgebra.transitionWeightJetFactor F j qp.1 c Bw (((m : ℝ) + 1) * Real.exp 1) *
            (Kn * Real.exp (-(c - 2 * η) * X))).sum :=
        list_sum_le' _ _ _ term
    _ = Cleanup.deletedWeightFactor F j w c Bw * (Kn * Real.exp (-(c - 2 * η) * X)) := by
        rw [list_sum_mul']
        rfl
    _ ≤ (∑ w ∈ O.derivatives, ∑ c ∈ P, Cleanup.deletedWeightFactor F j w c Bw) *
          (Kn * Real.exp (-(c - 2 * η) * X)) :=
        mul_le_mul_of_nonneg_right hfac (mul_nonneg hKn (Real.exp_nonneg _))
    _ = Mc * Real.exp (-(c - 2 * η) * X) := by ring

/-- **Narrowed children from the growth of a member.** Where the children `c ∈ P` of a prefix are demanded on the
admitted fringe, the side weight is at least `2K/η` and the own scale is at least `2K/η` times the closeness of the next
band's determination at the next node plus the entering cost of the next band, the jets of the children grow at most like
`exp (η Re Z_(j,j))` along every word of the member's request which its growth reads. -/
theorem narrowed_children_of_growth {L : PacketRequest m n k b} {Hg : RateThreshold m} {Kg : ℝ}
    (G : PacketLabelGrowthAt fam E L Hg Kg) (hKg : 0 ≤ Kg) (sign : Bool) (j : Fin m) (h : j.val + 1 < m)
    (α : Space j.val) (P : Finset ℝ) {η : ℝ} (words : O.derivatives ⊆ L.derivatives) {Hd Hc : RateThreshold m}
    (demand : ∀ q, ∀ c ∈ P, ∀ z ∈ (fam.test q).admittedRegion Hd sign j .fringe,
      (fam.test q).MainDemandAt L sign (PacketLabel.child j α c) z)
    (side : ∀ q, 2 * Kg ≤ η * (fam.test q).geometry.sideWeight)
    (close : ∀ q, ∀ z ∈ (fam.test q).admittedRegion Hc sign j .fringe,
      2 * Kg * (‖((fam.test q).geometry.determination sign j).scale ⟨j.val + 1, h⟩ z -
        ((fam.test q).geometry.determination sign ⟨j.val + 1, h⟩).scale ⟨j.val + 1, h⟩ z‖ +
          (fam.test q).path.enteringExceptional ⟨j.val + 1, h⟩) ≤
        η * (((fam.test q).geometry.determination sign j).scale j z).re) :
    ∀ q, ∀ c ∈ P, ∀ z ∈ (fam.test q).admittedRegion ⟨Hg.comparisons ++ (Hd.comparisons ++ Hc.comparisons)⟩ sign j .fringe,
      ∀ word ∈ O.derivatives,
        ‖((E q).raw sign (PacketLabel.child j α c)).jet word z‖ ≤
          1 * Real.exp (η * (((fam.test q).geometry.determination sign j).scale j z).re) := by
  intro q c hc z hz word hword
  have rG : Hg.Ready (fam.test q).path z.re := fun e he => hz.2.2 e (List.mem_append_left _ he)
  have rD : Hd.Ready (fam.test q).path z.re := fun e he =>
    hz.2.2 e (List.mem_append_right _ (List.mem_append_left _ he))
  have rC : Hc.Ready (fam.test q).path z.re := fun e he =>
    hz.2.2 e (List.mem_append_right _ (List.mem_append_right _ he))
  have hloss := child_raw_loss_on_fringe G hKg q sign j h α c ⟨hz.1, hz.2.1, rG⟩
    (demand q c hc z ⟨hz.1, hz.2.1, rD⟩) word (words hword) le_rfl (side q) (close q z ⟨hz.1, hz.2.1, rC⟩)
  rw [one_mul]
  exact (norm_le_exp_logPlusNorm _).trans (Real.exp_le_exp.mpr hloss)

end Hilbert16.CleanRoom.PositiveAnalytic

#print axioms Hilbert16.CleanRoom.PositiveAnalytic.weighted_children_of_narrowed
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.narrowed_children_of_growth
