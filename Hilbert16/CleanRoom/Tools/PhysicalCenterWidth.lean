import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeaf
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.CenterLimit
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Division
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HitLogPullback
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.PhysicalWidthCalibration
import Hilbert16.CleanRoom.Tools.UnboundedVisible
import Hilbert16.CleanRoom.WidthScale
import Hilbert16.PacketCalculus.LocalExponentSupport
import Hilbert16.Retest.PrefixSupport
/-! # The strict monomial root read on the physical ambient chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/-- A positive rescaling preserves the leading positive coordinate
of a flag exponent. -/
theorem positive_exponent_div {m : ℕ} (γ : Space m) (positive : 0 < exponentOfCoordinates m γ)
    {c : ℝ} (hc : 0 < c) : 0 < exponentOfCoordinates m (fun i => γ i / c) := by
  classical
  let S := Finset.univ.filter fun i => γ i ≠ 0
  have nonempty : S.Nonempty := by
    by_contra empty
    have eq : γ = 0 := by
      funext i
      by_contra hi
      exact empty ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    rw [eq,exponentOfCoordinates_zero] at positive
    exact (lt_irrefl _ positive)
  let j := S.min' nonempty
  have prev (i : Fin m) (hi : i < j) : γ i = 0 := by
    by_contra h
    exact (not_le_of_gt hi) (S.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  have pos : 0 < γ j := by
    have ne := (Finset.mem_filter.mp (S.min'_mem nonempty)).2
    rcases lt_or_gt_of_ne ne with neg | pos
    · have impossible := exponentOfCoordinates_lt_of_first_difference γ (0 : Space m) j
        (fun i hi => prev i hi) neg
      rw [exponentOfCoordinates_zero] at impossible
      exact (lt_asymm positive impossible).elim
    · exact pos
  rw [← exponentOfCoordinates_zero m]
  apply exponentOfCoordinates_lt_of_first_difference (0 : Space m) (fun i => γ i / c) j
  · intro i hi
    simp [prev i hi]
  · exact div_pos pos hc

namespace Endpoint

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {U E : Endpoint source}

/-- A vanishing scalar with a nonzero normalized unit has strict
positive leading exponent. -/
theorem UnitAt.strict_of_vanishing {i : Fin (E.d+1)} (unit : E.UnitAt i)
    (nz : ¬ (E.slots i).core.tree.array.IsZero)
    (vanish : Tendsto (E.samples i) atTop (𝓝 0)) : 0 < E.firstExponent i nz := by
  rcases (E.first_nonnegative i nz).eq_or_lt with zero | pos
  · obtain ⟨c,hc,lim⟩ := E.unit_quotient i unit nz
    have leading (a : ℕ) : E.leadingSize i nz a = 1 := by
      unfold Endpoint.leadingSize
      rw [← zero]
      have γ : exponentCoordinates E.m (0 : Retest.FlagExponent E.m) = 0 := by
        rw [← exponentOfCoordinates_zero E.m,exponentCoordinates_ofCoordinates]
      simp [RealPacketField.monomial,γ]
    have hlim : Tendsto (fun a => (E.samples i a : ℂ)) atTop (𝓝 c) := by
      change Tendsto (fun a => ((E.samples i a / E.leadingSize i nz a : ℝ) : ℂ)) atTop (𝓝 c) at lim
      simpa only [leading,div_one] using lim
    have hzero : Tendsto (fun a => (E.samples i a : ℂ)) atTop (𝓝 0) := by
      have conv := (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp vanish
      rw [Complex.ofReal_zero] at conv
      exact conv.congr fun _ => rfl
    exact (hc (tendsto_nhds_unique hlim hzero)).elim
  · exact pos

private theorem positive_cast_div {a b : ℕ} (h : b=a) (ν : Retest.FlagExponent b)
    (pos : 0 < ν) {c : ℝ} (hc : 0 < c) :
    0 < exponentOfCoordinates a (fun i => exponentCoordinates b ν (Fin.cast h.symm i) / c) := by
  subst a
  simpa only [Fin.cast_refl,id_eq,exponentOfCoordinates_coordinates] using
    (positive_exponent_div (exponentCoordinates b ν) (by rwa [exponentOfCoordinates_coordinates]) hc)

/-- The positive root of a leading monomial can be calculated on
the actual earlier ambient field. At the pulled center points its
value is exactly the leading root of the completed center. -/
theorem Earlier.root_monomial_width (h : U.Earlier E)
    (i : Fin (E.d+1)) (nz : ¬ (E.slots i).core.tree.array.IsZero)
    (positive : 0 < E.firstExponent i nz) (l : ℕ) (hl : 0 < l) :
    ∃ (w : StageWidth U), w.unit = .const 1 ∧ w.Regular U ∧ w.moderateUnit U ∧
      ∀ a, w.current U (U.inputAt E h (E.anchors.point a)) = InductionCases.centerScale E i nz l a := by
  let ν := E.firstExponent i nz
  let c : ℝ := 2 * (l : ℝ)
  have hc : 0 < c := by positivity
  obtain ⟨same,_⟩ := h.current
  let γ : Space E.m := fun i => exponentCoordinates E.m ν i / c
  let w : StageWidth U := ⟨γ ∘ Fin.cast same.symm,positive_cast_div same ν positive hc,.const 1⟩
  have paid := Width.pure_regular_moderate U _ w.strict
  refine ⟨w,rfl,paid.1,paid.2,?_⟩
  intro a
  rw [Width.current_product]
  simp only [w,StageHistory.value,PacketFormula.value,PacketFormula.eval]
  rw [RealPacketField.monomial,exponentCoordinates_ofCoordinates]
  change 1 * monomialValue U.field (γ ∘ Fin.cast same.symm) (U.inputAt E h (E.anchors.point a)) = _
  rw [one_mul,h.read_monomial same γ _ (E.anchors.admissible a)]
  unfold InductionCases.centerScale Endpoint.leadingSize
  change Real.exp (-(∑ j, γ j * E.field.scale (E.anchors.point a) j)) =
    (Real.exp (-(∑ j, exponentCoordinates E.m ν j * E.field.scale (E.anchors.point a) j))) ^ (1 / c)
  rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
  congr 1
  have eq : (∑ j, γ j * E.field.scale (E.anchors.point a) j) =
      (∑ j, exponentCoordinates E.m ν j * E.field.scale (E.anchors.point a) j) / c := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [γ]
    ring
  rw [eq]
  ring

end Endpoint

#print axioms positive_exponent_div
#print axioms Endpoint.UnitAt.strict_of_vanishing
#print axioms Endpoint.Earlier.root_monomial_width

end Hilbert16.CleanRoom
