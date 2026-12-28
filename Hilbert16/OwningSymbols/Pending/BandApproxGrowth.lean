import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.JetBoundDef
import Hilbert16.OwningSymbols.BandApprox
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
/-!
# Growth of a band approximation

Source: 04-calculus.tex:101–109.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}
  {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
  {E : ∀ a, PacketEvaluation C (A.test a)}

/- Proof sketch. `smooth` is the field. For the bound use `approx` at the cutoff `0 ≤ c`: the support is
nonnegative (`TailSeries.nonneg`), so `terms s 0 = ∅` (`TailSeries.mem_terms`), the sum over the
empty `attach` is `0`, and the bound is `K exp(η Re Z)`; representatives of the band logarithm
exist at every fringe point (`(E a).logarithm sign i i`, `locally_represented`, `logarithm_lift`;
fringe ⊆ room domain).
Tools: `Re Z_{i,i} ≥ 1` at ready fringe points from `displayedGrowth_point A a
(BandRoom.fringe_subset_belowSide _ hz) hr` with `displayedGrowthThreshold A`
(ExponentialMonomial/DisplayedFamilyGrowth.lean; provenance
`displayedGrowthThreshold_expressions`); thresholds are concatenations of comparison
lists; jet algebra `jetBound_add`, `jetBound_mul`, `jetBound_exp`, `jetBound_const_mul`
(ExponentialMonomial/Pending/JetBound*.lean), `JetBound.mono/of_le`; germ equality of jets
`complexIndependentJet_congr` (ImplicitRoots/Defects.lean) and `representative_jet_eq`
(PacketCalculus/LiftedEvaluation.lean); representatives of sums and products are
`AddRep`s (`liftedAdd`, PacketCalculus/ArithmeticCore.lean; `liftedMul`,
OwningSymbols/LiftedConstants.lean); jets of `W^a` with any loss `δ > 0`:
`transitionWeightJet_family_small_loss` (PacketCalculus/Pending/PolySourceAlgebra.lean),
after identifying `bandWeight` jets with `transitionWeightJet` (ExponentialMonomial/
MonomialEstimates.lean) through `representative_jet_eq` on the band logarithm (both
read `C.logarithm sign i i` at the lift of band `i`, `(E a).logarithm_lift`); a coefficient
outside the support vanishes on its domains (`TailSeries.absent_value`). -/
/-- A band approximation with a nonnegative maximal cutoff grows at most like its loss. -/
theorem bandApprox_growth {g : ι → Bool → ℂ → ComplexSpace (n + k) → ℂ} {s : TailSeries C D i hi} {N : ℕ} {η c : ℝ}
    (h : BandApprox A E g s N η c) (hc : 0 ≤ c) :
    FringeBound A E i g N η ∧ FringeSmooth A E i g := by
  -- Smoothness is the band approximation's own smoothness field.
  refine ⟨?_, h.smooth⟩
  -- At cutoff 0 the support contributes nothing, so the approximation bound is the growth bound.
  obtain ⟨K, H, hFam, happrox⟩ := h.approx 0 hc
  refine ⟨K, H, hFam, ?_⟩
  intro a sign z hz hready
  have hzdom : z ∈ ((A.test a).geometry.room sign i).domain :=
    BandRoom.belowSide_subset_domain _
      (BandRoom.fringe_subset_belowSide _ hz.1)
  obtain ⟨_, rlog, _, hzW, htag, hd⟩ :=
    ((E a).logarithm sign i i).locally_represented z hzdom
  let ρ : RepresentativeAt (C.logarithm sign i i) ((E a).lift sign i)
      ((A.test a).input z) :=
    ⟨rlog, (hd z ⟨hzW, hzdom⟩).1, htag.trans ((E a).logarithm_lift sign i i)⟩
  have hnone : ∀ t : ℝ, t ∉ s.terms 0 := by
    intro t ht
    rcases (s.mem_terms 0 t).mp ht with ⟨hsupp, hlt⟩
    exact lt_irrefl t (lt_of_lt_of_le hlt (s.nonneg t hsupp))
  have hr : ∀ c' ∈ s.terms 0,
      RepresentativeAt ((s.coef c').fn sign) ((E a).lift sign ⟨i.val + 1, hi⟩)
        ((A.test a).input z) :=
    fun c' hc' => absurd hc' (hnone c')
  have hJ := happrox a sign z hz hready ρ hr
  have hfeq : (fun y => g a sign z y - ∑ c' ∈ (s.terms 0).attach,
      bandWeight ρ c'.1 y *
        ((s.coef c'.1).fn sign).value (hr c'.1 c'.2).representative y) =
      g a sign z := by
    funext y
    rw [Finset.sum_eq_zero (fun c' _ => absurd c'.2 (hnone c'.1)), sub_zero]
  rw [hfeq] at hJ
  rw [show -(0 - η) = η from (neg_sub 0 η).trans (sub_zero η)] at hJ
  exact hJ

end Hilbert16.OwningSymbols
