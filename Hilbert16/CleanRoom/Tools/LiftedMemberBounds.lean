import Hilbert16.Blueprint.Elimination.CommonDomains.SourceBlock
import Hilbert16.Blueprint.Elimination.CommonDomains.UnknownBlock
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.LayoutAssembly
import Hilbert16.CleanRoom.LayoutInverseBounds
import Hilbert16.CleanRoom.LayoutReadingJets
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.SolveSlotNear
import Hilbert16.CleanRoom.Tools.LiftedMemberJacobian
import Hilbert16.CleanRoom.Tools.PassiveRecordSchur
import Hilbert16.EliminationNumerics.Blocks
/-! # The bounds of a member with one added input

A layout with one exogenous input whose square is the square of an earlier
layout with an identity block for the exogenous input, and whose output is the
output of the earlier layout, both read along a clock, has the forward jets of
the earlier layout. With a power room about its anchors and its inverse
Jacobian bound it has the bounds of a member in every width of which a fixed
power stays below the earlier width along the clock. Its output does not see
the exogenous input, so the inverse records vanish and the bounds hold at every
record accuracy.
Source: `05-elimination.tex:84–98,184–229,352–383,818–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationNumerics
open scoped Topology ContDiff

/-- The jets of a map read through a linear map of norm at most one are at most
those of the map. -/
theorem norm_iteratedFDeriv_comp_clm_le_of_contDiffAt {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : E →L[ℝ] F) (norm : ‖A‖ ≤ 1) {g : F → G} {x : E} {j : ℕ}
    (smooth : ContDiffAt ℝ j g (A x)) :
    ‖iteratedFDeriv ℝ j (g ∘ A) x‖ ≤ ‖iteratedFDeriv ℝ j g (A x)‖ := by
  obtain ⟨U, hU, op, mem⟩ := _root_.mem_nhds_iff.mp (smooth.eventually (natCast_ne_infty j))
  have on : ContDiffOn ℝ j g U := fun y hy =>
    (show ContDiffAt ℝ j g y from hU hy).contDiffWithinAt
  have pre := op.preimage A.continuous
  have comp := A.iteratedFDerivWithin_comp_right on op.uniqueDiffOn
    pre.uniqueDiffOn mem (i := j) le_rfl
  rw [iteratedFDerivWithin_of_isOpen j pre (show x ∈ A ⁻¹' U from mem),
    iteratedFDerivWithin_of_isOpen j op mem] at comp
  rw [comp]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have prod : ∏ _ : Fin j, ‖A‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) norm
  exact mul_le_of_le_one_right (norm_nonneg _) prod

/-- The jets of a map of the source block with the identity on the unknown
block exceed those of the map by at most one. -/
theorem norm_iteratedFDeriv_identityBlock_le {n p : ℕ} {f : Space n → Space n} {y : Space (n + p)}
    {j : ℕ} (hj : 1 ≤ j) (hf : ContDiffAt ℝ j f (Elimination.sourceBlock y)) :
    ‖iteratedFDeriv ℝ j
        (fun z : Space (n + p) => Fin.append (f (Elimination.sourceBlock z)) (Elimination.unknownBlock z)) y‖ ≤
      ‖iteratedFDeriv ℝ j f (Elimination.sourceBlock y)‖ + 1 := by
  have eq : (fun z : Space (n + p) => Fin.append (f (Elimination.sourceBlock z)) (Elimination.unknownBlock z)) =
      fun z => srcIncl n p ((f ∘ srcProj n p) z) + (unkIncl n p ∘L unkProj n p) z := by
    funext z
    rw [append_eq_add]
    rfl
  have h₀ : ContDiffAt ℝ j (f ∘ srcProj n p) y := hf.comp y (srcProj n p).contDiff.contDiffAt
  have h₁ : ContDiffAt ℝ j (fun z => srcIncl n p ((f ∘ srcProj n p) z)) y :=
    (srcIncl n p).contDiff.contDiffAt.comp y h₀
  have h₂ : ContDiffAt ℝ j (fun z => (unkIncl n p ∘L unkProj n p) z) y :=
    (unkIncl n p ∘L unkProj n p).contDiff.contDiffAt
  rw [eq, fun_iteratedFDeriv_add_apply h₁ h₂]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have left : ‖iteratedFDeriv ℝ j (srcIncl n p ∘ (f ∘ srcProj n p)) y‖ ≤
        ‖srcIncl n p‖ * ‖iteratedFDeriv ℝ j (f ∘ srcProj n p) y‖ :=
      (srcIncl n p).norm_iteratedFDeriv_comp_left h₀ le_rfl
    have right : ‖iteratedFDeriv ℝ j (f ∘ srcProj n p) y‖ ≤
        ‖iteratedFDeriv ℝ j f (Elimination.sourceBlock y)‖ :=
      norm_iteratedFDeriv_comp_clm_le_of_contDiffAt (srcProj n p) norm_srcProj_le hf
    calc ‖iteratedFDeriv ℝ j (fun z => srcIncl n p ((f ∘ srcProj n p) z)) y‖
        ≤ ‖srcIncl n p‖ * ‖iteratedFDeriv ℝ j (f ∘ srcProj n p) y‖ := left
      _ ≤ 1 * ‖iteratedFDeriv ℝ j f (Elimination.sourceBlock y)‖ :=
          mul_le_mul norm_srcIncl_le right (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  · refine (norm_iteratedFDeriv_clm_le _ y hj).trans ?_
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have a := norm_unkIncl_le (n := n) (p := p)
    have b := norm_unkProj_le (n := n) (p := p)
    have c := norm_nonneg (unkIncl n p)
    nlinarith

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Layout

/-- The square of a layout is smooth of every order in its domain. -/
theorem square_contDiffAt {X I E : Endpoint source} {C : Segment X I E} {e r : ℕ} (L : Layout C e r)
    {i : ℕ} {x : Space (X.n + e)} (inside : x ∈ L.domain i) (N : WithTop ℕ∞) :
    ContDiffAt ℝ N (L.square i) x := by
  let g := coordinateSelector (𝕜 := ℝ) L.squarePosition
  have eq : L.square i =ᶠ[𝓝 x] g ∘ C.atStart ∘ L.assemble i := by
    filter_upwards [(L.domain_open i).mem_nhds inside] with y hy
    exact funext (L.square_read i y hy)
  have read : ContDiffAt ℝ N C.atStart (L.assemble i x) :=
    (C.earlier.analytic_input _ inside).contDiffAt
  exact (g.contDiff.contDiffAt.comp x (read.comp x
    ((L.assemble_contDiff i).of_le le_top).contDiffAt)).congr_of_eventuallyEq eq

/-- The output of a layout is smooth of every order in its domain. -/
theorem output_contDiffAt {X I E : Endpoint source} {C : Segment X I E} {e r : ℕ} (L : Layout C e r)
    {i : ℕ} {x : Space (X.n + e)} (inside : x ∈ L.domain i) (N : WithTop ℕ∞) :
    ContDiffAt ℝ N (L.output i) x := by
  let g := coordinateSelector (𝕜 := ℝ) L.records
  have read : ContDiffAt ℝ N C.atStart (L.assemble i x) :=
    (C.earlier.analytic_input _ inside).contDiffAt
  exact g.contDiff.contDiffAt.comp x (read.comp x ((L.assemble_contDiff i).of_le le_top).contDiffAt)

private theorem inv_pow_le_of_pow_le {ρ σ : ℝ} {N j : ℕ} (hρ : 0 < ρ) (h : ρ ^ N ≤ σ) :
    (σ ^ j)⁻¹ ≤ (ρ ^ (N * j))⁻¹ := by
  have pos : 0 < ρ ^ (N * j) := pow_pos hρ _
  have le : ρ ^ (N * j) ≤ σ ^ j := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_pos hρ N).le h j
  exact (inv_le_inv₀ (pos.trans_le le) pos).mpr le

private theorem one_le_inv_pow {ρ : ℝ} {j : ℕ} (hρ : 0 < ρ) (one : ρ ≤ 1) : 1 ≤ (ρ ^ j)⁻¹ :=
  (one_le_inv₀ (pow_pos hρ j)).mpr (pow_le_one₀ hρ.le one)

variable {X I V J E : Endpoint source} {B : Segment X I V} {C : Segment X J E} {r : ℕ}

set_option maxHeartbeats 1600000 in
/-- A layout with one exogenous input whose square is the square of an earlier
layout with an identity block and whose output is the earlier output, read along
a clock, with a power room about its anchors and an inverse Jacobian bound in
the earlier width along the clock, has bounds at every record accuracy in a
width of which a fixed power stays below the earlier width along the clock. The
powers are fixed by the order, the powers of the earlier layout, the power of
the comparison of the widths, the power of the room and the loss, before the
layouts. -/
theorem lifted_bounds (order N R₀ loss : ℕ) (old : Powers) :
    ∃ powers : Powers, ∀ {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
      {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
      {X I V J E : Endpoint source} {B : Segment X I V} {C : Segment X J E} {r : ℕ}
      (L : Layout B 0 r) (M : Layout C 1 r) {t : ℕ → ℕ} {σ ρ : ℕ → ℝ} {c₀ : ℝ},
      Tendsto t atTop atTop → 0 < c₀ →
      L.Bounds σ order old none →
      M.JacobianBound id M.anchor (σ ∘ t) loss →
      Tendsto ρ atTop (𝓝 0) →
      (∀ᶠ a in atTop, 0 < ρ a ∧ ρ a ≤ 1 ∧ ρ a ^ N ≤ σ (t a)) →
      (∀ᶠ a in atTop, ball (M.anchor a) (c₀ * ρ a ^ R₀) ⊆ M.domain a) →
      (∀ᶠ a in atTop, Elimination.sourceBlock (M.anchor a) = L.anchor (t a)) →
      (∀ᶠ a in atTop, ∀ z ∈ M.domain a,
        M.square a z = Fin.append (L.square (t a) (Elimination.sourceBlock z)) (Elimination.unknownBlock z)) →
      (∀ᶠ a in atTop, ∀ z ∈ M.domain a, M.output a z = L.output (t a) (Elimination.sourceBlock z)) →
      ∀ accuracy : Option ℕ, M.Bounds ρ order powers accuracy := by
  let R := max R₀ (N * old.availableSource)
  obtain ⟨powers, _, _, forward⟩ := boundsAt_of_forward order R (N * loss)
    (fun j => N * old.forward j) (fun j => N * old.record j)
  refine ⟨powers, ?_⟩
  intro T m n k F b P A source X I V J E B C r L M t σ ρ c₀ ht hc₀ bounds jacobian tends scale room anchor
    square output
  obtain ⟨cB, a₀, a₁, KB, hcB, _, _, hKB, near⟩ := bounds
  obtain ⟨KJ, hKJ, jac⟩ := jacobian
  have good := (ht.eventually near).and (scale.and (room.and (anchor.and (square.and (output.and jac)))))
  obtain ⟨start, hstart⟩ := eventually_atTop.mp good
  let c := min c₀ cB
  have hc : 0 < c := lt_min hc₀ hcB
  let K := KB + KJ + 1
  have hK : 0 < K := by show 0 < KB + KJ + 1; linarith
  have unit : ∀ q ≥ start, 0 < ρ q ∧ ρ q ≤ 1 := fun q hq => ⟨(hstart q hq).2.1.1, (hstart q hq).2.1.2.1⟩
  have domain : ∀ q ≥ start, ball (M.anchor q) (c * ρ q ^ R) ⊆ M.domain q := by
    intro q hq
    obtain ⟨_, ⟨pos, one, _⟩, rm, _⟩ := hstart q hq
    refine (ball_subset_ball ?_).trans rm
    exact mul_le_mul (min_le_left _ _) (pow_le_pow_of_le_one pos.le one (le_max_left _ _))
      (pow_nonneg pos.le _) hc₀.le
  have inBlock : ∀ q ≥ start, ∀ x ∈ ball (M.anchor q) (c * ρ q ^ R),
      Elimination.sourceBlock x ∈ ball (L.anchor (t q)) (cB * σ (t q) ^ old.availableSource) := by
    intro q hq x hx
    obtain ⟨_, ⟨pos, one, le⟩, _, anc, _⟩ := hstart q hq
    rw [mem_ball, ← anc]
    have lip : dist (Elimination.sourceBlock x) (Elimination.sourceBlock (M.anchor q)) ≤ dist x (M.anchor q) := by
      rw [dist_eq_norm, dist_eq_norm, ← sourceBlock_sub]
      exact norm_sourceBlock_le _
    refine lip.trans_lt (lt_of_lt_of_le (mem_ball.mp hx) ?_)
    have p₁ : ρ q ^ R ≤ ρ q ^ (N * old.availableSource) :=
      pow_le_pow_of_le_one pos.le one (le_max_right _ _)
    have p₂ : ρ q ^ (N * old.availableSource) ≤ σ (t q) ^ old.availableSource := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (pow_pos pos N).le le _
    exact mul_le_mul (min_le_right _ _) (p₁.trans p₂) (pow_nonneg pos.le _) hcB.le
  have smooth : ∀ q ≥ start, ContDiffOn ℝ (max order 2) (M.square (id q)) (ball (M.anchor q) (c * ρ q ^ R)) :=
    fun q hq x hx => (M.square_contDiffAt (domain q hq hx) _).contDiffWithinAt
  have invertible : ∀ q ≥ start, (fderiv ℝ (M.square (id q)) (M.anchor q)).IsInvertible :=
    fun q hq => (hstart q hq).2.2.2.2.2.2.1
  have inverse : ∀ q ≥ start, ‖(fderiv ℝ (M.square (id q)) (M.anchor q)).inverse‖ ≤
      K * (ρ q ^ (N * loss))⁻¹ := by
    intro q hq
    obtain ⟨_, ⟨pos, _, le⟩, _, _, _, _, _, bound⟩ := hstart q hq
    refine bound.trans ?_
    have conv : ((σ ∘ t) q ^ loss)⁻¹ ≤ (ρ q ^ (N * loss))⁻¹ := inv_pow_le_of_pow_le pos le
    have nonneg : 0 ≤ (ρ q ^ (N * loss))⁻¹ := inv_nonneg.mpr (pow_nonneg pos.le _)
    calc KJ * ((σ ∘ t) q ^ loss)⁻¹ ≤ KJ * (ρ q ^ (N * loss))⁻¹ := mul_le_mul_of_nonneg_left conv hKJ.le
      _ ≤ K * (ρ q ^ (N * loss))⁻¹ := mul_le_mul_of_nonneg_right (by show KJ ≤ KB + KJ + 1; linarith) nonneg
  have jets : ∀ q ≥ start, ∀ x ∈ ball (M.anchor q) (c * ρ q ^ R), ∀ j, 1 ≤ j → j ≤ max order 2 →
      ‖iteratedFDeriv ℝ j (M.square (id q)) x‖ ≤ K * (ρ q ^ (N * old.forward j))⁻¹ ∧
      ‖iteratedFDeriv ℝ j (M.output (id q)) x‖ ≤ KB * (ρ q ^ (N * old.record j))⁻¹ := by
    intro q hq x hx j hj horder
    obtain ⟨blk, ⟨pos, one, le⟩, _, _, sq, out, _⟩ := hstart q hq
    have inside : x ∈ M.domain q := domain q hq hx
    have src := inBlock q hq x hx
    obtain ⟨blockRoom, _, blockJets, _⟩ := blk
    have srcDomain : Elimination.sourceBlock x ∈ L.domain (t q) := blockRoom src
    obtain ⟨jetSquare, jetOutput⟩ := blockJets _ src j hj horder
    have sqNear : M.square q =ᶠ[𝓝 x] fun z =>
        Fin.append (L.square (t q) (Elimination.sourceBlock z)) (Elimination.unknownBlock z) := by
      filter_upwards [(M.domain_open q).mem_nhds inside] with z hz using sq z hz
    have outNear : M.output q =ᶠ[𝓝 x] L.output (t q) ∘ srcProj X.n 1 := by
      filter_upwards [(M.domain_open q).mem_nhds inside] with z hz using out z hz
    have nonnegF : 0 ≤ (ρ q ^ (N * old.forward j))⁻¹ := inv_nonneg.mpr (pow_nonneg pos.le _)
    refine ⟨?_, ?_⟩
    · change ‖iteratedFDeriv ℝ j (M.square q) x‖ ≤ _
      rw [(sqNear.iteratedFDeriv ℝ j).eq_of_nhds]
      have sm : ContDiffAt ℝ j (L.square (t q)) (Elimination.sourceBlock x) := L.square_contDiffAt srcDomain _
      refine (norm_iteratedFDeriv_identityBlock_le (n := X.n) (p := 1) (f := L.square (t q)) hj sm).trans ?_
      have conv := inv_pow_le_of_pow_le (j := old.forward j) pos le
      have unitInv := one_le_inv_pow (j := N * old.forward j) pos one
      have hKB' : KB + 1 ≤ K := by show KB + 1 ≤ KB + KJ + 1; linarith
      calc ‖iteratedFDeriv ℝ j (L.square (t q)) (Elimination.sourceBlock x)‖ + 1
          ≤ KB * (σ (t q) ^ old.forward j)⁻¹ + 1 := add_le_add jetSquare le_rfl
        _ ≤ KB * (ρ q ^ (N * old.forward j))⁻¹ + (ρ q ^ (N * old.forward j))⁻¹ :=
            add_le_add (mul_le_mul_of_nonneg_left conv hKB.le) unitInv
        _ = (KB + 1) * (ρ q ^ (N * old.forward j))⁻¹ := by ring
        _ ≤ K * (ρ q ^ (N * old.forward j))⁻¹ := mul_le_mul_of_nonneg_right hKB' nonnegF
    · change ‖iteratedFDeriv ℝ j (M.output q) x‖ ≤ _
      rw [(outNear.iteratedFDeriv ℝ j).eq_of_nhds]
      have sm : ContDiffAt ℝ j (L.output (t q)) (srcProj X.n 1 x) := L.output_contDiffAt srcDomain _
      refine (norm_iteratedFDeriv_comp_clm_le_of_contDiffAt (srcProj X.n 1) norm_srcProj_le sm).trans ?_
      have conv := inv_pow_le_of_pow_le (j := old.record j) pos le
      exact jetOutput.trans (mul_le_mul_of_nonneg_left conv hKB.le)
  have bnone : M.Bounds ρ order powers none :=
    forward M id M.anchor ρ c K KB start tends unit hc hK domain smooth invertible inverse jets
  intro accuracy
  cases accuracy with
  | none => exact bnone
  | some _ =>
    obtain ⟨c', s₀, s₁, K', hc', hs₀, hs₁, hK', ev⟩ := bnone
    refine ⟨c', s₀, s₁, K', hc', hs₀, hs₁, hK', ?_⟩
    filter_upwards [ev, square, output, scale] with a ha hsq hout hsc
    obtain ⟨d₁, d₂, d₃, d₄, d₅, inv, _⟩ := ha
    refine ⟨d₁, d₂, d₃, d₄, d₅, inv, fun p _ y hy => ?_⟩
    rw [Layout.inverseRecords_eq_zero_of_product inv d₂ (L.square (t a)) (L.output (t a)) hsq hout hy]
    simp only [norm_zero]
    exact mul_nonneg hK'.le (pow_nonneg hsc.1.le _)

end Layout

#print axioms norm_iteratedFDeriv_comp_clm_le_of_contDiffAt
#print axioms norm_iteratedFDeriv_identityBlock_le
#print axioms Layout.square_contDiffAt
#print axioms Layout.output_contDiffAt
#print axioms Layout.lifted_bounds

end Hilbert16.CleanRoom
