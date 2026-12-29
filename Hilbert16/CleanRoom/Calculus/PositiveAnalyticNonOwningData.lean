import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.CleanRoom.Calculus.CleanedTransitions
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLastBand
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNonOwningParts
/-! # The members' non-owning data at every band

The members' data for the transition of a nonzero prefix (`PositiveAnalytic.NonOwningMemberInputs`) on the weakening of
a family on which every member has differentiated bounds at its transitions at the member prefixes, cut canonically.
The domain of an absent zero child at a member prefix follows from its demand, by the coverage of the bounds
(`PositiveAnalytic.nonOwningZero_of_demand`). Below the last band the weighted canonical children at every member prefix
lose at most the one rate `PositiveAnalytic.memberChildRate` by the growth of the members, where the children are
demanded on the owning fringe in the request of the growth and the side weight is at least four times the growth
constant over that rate (`PositiveAnalytic.nonOwningMemberInputs_of_growth`). At the last band the children of every
prefix are terminal labels, bounded where the room of the request fits their coefficients, so their weighted children
lose at most any positive rate (`PositiveAnalytic.weighted_terminal_children_at`); there the cleaned transition at the
zero prefix holds for positive members (`PositiveAnalytic.cleaned_last`), and the non-owning data follow from the
positivity, the fit of the room and the demand of the zero children alone (`PositiveAnalytic.nonOwningMemberInputs_last`).
Together: `PositiveAnalytic.nonOwningMemberInputs_of_band`.
Source: `04-calculus.tex:95–109,141–158,291–306,407–415,616–652`. -/

noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation ordinaryLimitTuple)
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-! ### The terminal children at a prefix -/

section Member

variable {K : PacketCore Tag F n b} {O : PacketRequest m n k b} {ι : Type} {fam : ControlledPacketTests F b O ι}
  {E : ∀ q, PacketEvaluation K (fam.test q)}

/-- **The weighted terminal children at a prefix.** At the last band, where the room of the request fits the
coefficients of the children of the truncation of a requested transition `⟨sign, j, α, Mb⟩`, its weighted children lose
at most any positive rate `ρ` of their exponents along every requested word, past one threshold in the expressions of the
family. -/
theorem weighted_terminal_children_at (Bd : DifferentiatedPacketBounds fam E) (sign : Bool) (j : Fin m)
    (hj : j.val + 1 = m) {α : Space j.val} {Mb : ℝ} (ht : (⟨sign, j, α, Mb⟩ : TransitionRequest m) ∈ O.transitions)
    {ρ : ℝ} (hρ : 0 < ρ)
    (fits : ∀ c ∈ (Bd.transition _ ht).truncation.terms, ∀ h : (PacketLabel.child j α c).1 = Fin.last m,
      closure O.ordinary.larger ⊆ (K.coefficient sign ((PacketLabel.child j α c).terminalExponent h)).domain) :
    ∃ (Mc : ℝ) (Hw : RateThreshold m), 0 ≤ Mc ∧ (∀ e ∈ Hw.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      ∀ q, ∀ c ∈ (Bd.transition _ ht).truncation.terms,
        ∀ z ∈ (fam.test q).admittedRegion Bd.threshold sign j .fringe, Hw.Ready (fam.test q).path z.re →
        ∀ w ∈ O.derivatives,
          ‖((wordSplits w).map fun qp => transitionWeightJet (E q) sign j c qp.1 z *
            ((E q).raw sign (PacketLabel.child j α c)).jet qp.2 z).sum‖ ≤
              Mc * Real.exp (-(c - ρ) * (((fam.test q).geometry.determination sign j).scale j z).re) := by
  obtain ⟨M, M0, bound⟩ := exists_terminal_child_bound (fam := fam) (E := E) sign j hj α _ fits
  have hη : 0 < ρ / 2 := half_pos hρ
  have narrowed : ∀ q, ∀ c ∈ (Bd.transition _ ht).truncation.terms,
      ∀ z ∈ (fam.test q).admittedRegion Bd.threshold sign j .fringe, ∀ word ∈ O.derivatives,
        ‖((E q).raw sign (PacketLabel.child j α c)).jet word z‖ ≤
          M * Real.exp (ρ / 2 * (((fam.test q).geometry.determination sign j).scale j z).re) := by
    intro q c hc z hz word hword
    have room := (fam.test q).admittedRegion_subset_domain Bd.threshold sign j .fringe hz
    have dom : z ∈ (E q).domain sign (PacketLabel.child j α c) :=
      (transition_paid_domains (⟨sign, j, α, Mb⟩ : TransitionRequest m) _
        ((Bd.transition _ ht).evaluation q) hz).2 c hc
    have hX := (scale_re_pos_of_room (fam.test q).geometry (le_refl j) room).le
    calc ‖((E q).raw sign (PacketLabel.child j α c)).jet word z‖ ≤ M := bound q c hc sign j z room dom word hword
      _ = M * 1 := (mul_one M).symm
      _ ≤ M * Real.exp (ρ / 2 * (((fam.test q).geometry.determination sign j).scale j z).re) :=
        mul_le_mul_of_nonneg_left (Real.one_le_exp (mul_nonneg hη.le hX)) M0
  obtain ⟨Mc, Hw, hMc, hHw, hw⟩ :=
    weighted_children_of_narrowed Bd sign j α _ hη M0 Bd.threshold_expressions narrowed
  refine ⟨Mc, Hw, hMc, hHw, fun q c hc z hz hr w hw' => ?_⟩
  have hbound := hw q c hc z hz hr w hw'
  rwa [show 2 * (ρ / 2) = ρ by ring] at hbound

end Member

/-! ### The members -/

variable {C : PacketCore Tag F n b} {s : ℕ} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}
  {O R' : PacketRequest m n k b} {ι : Type} (fam : ControlledPacketTests F b O ι)
  (E : ∀ i q, PacketEvaluation (A.core i) (fam.test q)) (Bd : ∀ i, DifferentiatedPacketBounds fam (E i))

/-- **The domain of the zero children from their demand.** Where the zero child of every member prefix is demanded in
the family's request on the admitted owning fringe past the threshold of a member's bounds, it is evaluated there, by
the coverage of the bounds, also where it is not a child. -/
theorem nonOwningZero_of_demand (sign : Bool) (j : Fin m) {μ : Space j.val}
    (demand : ∀ i q, ∀ ν ∈ sourcePrefixes A sign j.castSucc μ,
      ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe,
        (fam.test q).MainDemandAt O sign (PacketLabel.child j ν 0) z) :
    ∀ i q, ∀ ν ∈ sourcePrefixes A sign j.castSucc μ,
      ∀ z ∈ (fam.test q).admittedRegion (Bd i).threshold sign j .fringe,
        0 ∉ (A.core i).tree.children sign j ν → z ∈ (E i q).domain sign (PacketLabel.child j ν 0) :=
  fun i q ν hν z hz _ => ((Bd i).coverage q z hz.2).1 sign _ (demand i q ν hν z hz)

end Hilbert16.CleanRoom.PositiveAnalytic
