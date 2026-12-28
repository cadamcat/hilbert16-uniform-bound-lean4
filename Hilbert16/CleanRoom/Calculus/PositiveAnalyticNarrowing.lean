import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticChildGrowth
/-! # The narrowing of the owning fringe

On the owning fringe of a band the later scales of its determination have positive real parts, and the side buffer
bounds the next one by the own scale divided by the side weight (`PositiveAnalytic.next_scale_re_le_side`). Where the
determination of the next band is close to it at the next node, as it is where the two backgrounds are close, the
next band's own scale is bounded the same way up to that closeness (`PositiveAnalytic.child_scale_re_le`). So the
logarithmic loss `K Re Z_(j+1,j+1) + K D_(j+1)` of a child of the band is at most `η Re Z_(j,j)` once the side weight
is at least `2K/η` and the own scale exceeds a multiple of the closeness and the entering cost
(`PositiveAnalytic.child_loss_le`, `PositiveAnalytic.child_raw_loss_on_fringe`).
Source: `02-flags.tex:581–634,735–767`; `03-separation.tex:114–132`; `04-calculus.tex:141–158,288–304`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section Geometry

variable {P : FreePath F} (G : AngularGeometry P)

/-- On a room the scales of the band's determination at its own and later nodes have positive real parts. -/
theorem scale_re_pos_of_room {sign : Bool} {j i : Fin m} (hji : j ≤ i) {z : ℂ}
    (hz : z ∈ (G.room sign j).domain) : 0 < ((G.determination sign j).scale i z).re := by
  have hbuf := G.retained_buffer sign j i z hji hz
  have hpos : 0 < P.scale i z.re / (1 + P.referenceLog i z.re) ^ G.bufferPower := by
    have hlog := G.reference_positive sign j i z.re hz.1
    have hs : 0 < P.scale i z.re := Real.exp_pos _
    positivity
  exact hpos.trans_le hbuf

/-- **The next scale on the owning fringe.** On the owning fringe of a band the real part of the next scale of its
determination is at most its own scale divided by the side weight. -/
theorem next_scale_re_le_side (sign : Bool) (j : Fin m) (h : j.val + 1 < m) {z : ℂ}
    (hz : z ∈ (G.room sign j).fringe) :
    ((G.determination sign j).scale ⟨j.val + 1, h⟩ z).re ≤
      ((G.determination sign j).scale j z).re / G.sideWeight := by
  have hdom : z ∈ (G.room sign j).domain :=
    (G.room sign j).belowSide_subset_domain ((G.room sign j).fringe_subset_belowSide hz)
  have hbuf := G.side_buffer sign j z hz
  have hnext : j < (⟨j.val + 1, h⟩ : Fin m) := Fin.lt_def.mpr (Nat.lt_succ_self _)
  have hsum : ((G.determination sign j).scale ⟨j.val + 1, h⟩ z).re ≤
      ∑ i ∈ Finset.univ.filter (j < ·), ((G.determination sign j).scale i z).re :=
    Finset.single_le_sum (f := fun i => ((G.determination sign j).scale i z).re)
      (fun i hi => (scale_re_pos_of_room G (Finset.mem_filter.mp hi).2.le hdom).le)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnext⟩)
  have hT : 0 < P.scale j z.re / (G.constant * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1)) := by
    have hlog := G.reference_positive sign j j z.re hz.1.1
    have hs : 0 < P.scale j z.re := Real.exp_pos _
    have hr : 0 < Real.rpow (P.referenceLog j z.re) (G.sidePower + 1) := Real.rpow_pos_of_pos (by linarith) _
    have hc := G.constant_positive
    positivity
  have hA := G.sideWeight_positive
  rw [le_div_iff₀ hA]
  nlinarith

/-- **The next band's own scale on the owning fringe.** Where the determination of the next band is within `δ` of the
band's at the next node, the next band's own scale is at most the band's own scale divided by the side weight, plus
`δ`. -/
theorem child_scale_re_le (sign : Bool) (j : Fin m) (h : j.val + 1 < m) {z : ℂ}
    (hz : z ∈ (G.room sign j).fringe) {δ : ℝ}
    (hclose : ‖(G.determination sign j).scale ⟨j.val + 1, h⟩ z -
      (G.determination sign ⟨j.val + 1, h⟩).scale ⟨j.val + 1, h⟩ z‖ ≤ δ) :
    ((G.determination sign ⟨j.val + 1, h⟩).scale ⟨j.val + 1, h⟩ z).re ≤
      ((G.determination sign j).scale j z).re / G.sideWeight + δ := by
  have hre := Complex.re_le_norm ((G.determination sign ⟨j.val + 1, h⟩).scale ⟨j.val + 1, h⟩ z -
    (G.determination sign j).scale ⟨j.val + 1, h⟩ z)
  rw [Complex.sub_re, norm_sub_rev] at hre
  have hside := next_scale_re_le_side G sign j h hz
  linarith

/-- **The loss of a child on the owning fringe.** With the side weight at least `2K/η` and the own scale at least
`2K/η` times the closeness plus the entering cost, the loss `K Re Z_(j+1,j+1) + K D` is at most `η Re Z_(j,j)`. -/
theorem child_loss_le (sign : Bool) (j : Fin m) (h : j.val + 1 < m) {z : ℂ}
    (hz : z ∈ (G.room sign j).fringe) {δ K η D : ℝ} (hK : 0 ≤ K)
    (hclose : ‖(G.determination sign j).scale ⟨j.val + 1, h⟩ z -
      (G.determination sign ⟨j.val + 1, h⟩).scale ⟨j.val + 1, h⟩ z‖ ≤ δ)
    (hside : 2 * K ≤ η * G.sideWeight)
    (hfar : 2 * K * (δ + D) ≤ η * ((G.determination sign j).scale j z).re) :
    K * ((G.determination sign ⟨j.val + 1, h⟩).scale ⟨j.val + 1, h⟩ z).re + K * D ≤
      η * ((G.determination sign j).scale j z).re := by
  have hdom : z ∈ (G.room sign j).domain :=
    (G.room sign j).belowSide_subset_domain ((G.room sign j).fringe_subset_belowSide hz)
  have hZ := (scale_re_pos_of_room G (le_refl j) hdom).le
  have hA := G.sideWeight_positive
  have hc := child_scale_re_le G sign j h hz hclose
  set Z := ((G.determination sign j).scale j z).re
  have h1 : K * ((G.determination sign ⟨j.val + 1, h⟩).scale ⟨j.val + 1, h⟩ z).re ≤ K * (Z / G.sideWeight + δ) :=
    mul_le_mul_of_nonneg_left hc hK
  have h2 : K * (Z / G.sideWeight) ≤ η / 2 * Z := by
    rw [mul_div_assoc', div_le_iff₀ hA]
    nlinarith
  nlinarith

end Geometry

variable {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} {L : PacketRequest m n k b} {H : RateThreshold m} {K : ℝ}

/-- **A child is small on the admitted fringe of its parent.** Where the child label of a band is demanded on the
admitted fringe of the band, the side weight is at least `2K/η`, the next band's determination is within `δ` at the
next node and the own scale is at least `2K/η` times `δ` plus the entering cost of the next band, the child loses at
most `η` times the own scale of the band. -/
theorem child_raw_loss_on_fringe (P : PacketLabelGrowthAt A E L H K) (hK : 0 ≤ K) (i : ι) (sign : Bool) (j : Fin m)
    (h : j.val + 1 < m) (α : Space j.val) (c : ℝ) {z : ℂ} (hz : z ∈ (A.test i).admittedRegion H sign j .fringe)
    (hd : (A.test i).MainDemandAt L sign (PacketLabel.child j α c) z)
    (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ L.derivatives) {δ η : ℝ}
    (hclose : ‖((A.test i).geometry.determination sign j).scale ⟨j.val + 1, h⟩ z -
      ((A.test i).geometry.determination sign ⟨j.val + 1, h⟩).scale ⟨j.val + 1, h⟩ z‖ ≤ δ)
    (hside : 2 * K ≤ η * (A.test i).geometry.sideWeight)
    (hfar : 2 * K * (δ + (A.test i).path.enteringExceptional ⟨j.val + 1, h⟩) ≤
      η * (((A.test i).geometry.determination sign j).scale j z).re) :
    logPlusNorm (((E i).raw sign (PacketLabel.child j α c)).jet word z) ≤
      η * (((A.test i).geometry.determination sign j).scale j z).re :=
  (child_raw_growth_on_fringe P i sign j h α c hz hd word hw).trans
    (child_loss_le (A.test i).geometry sign j h hz.1 hK hclose hside hfar)

end Hilbert16.CleanRoom.PositiveAnalytic

#print axioms Hilbert16.CleanRoom.PositiveAnalytic.scale_re_pos_of_room
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.next_scale_re_le_side
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.child_scale_re_le
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.child_loss_le
#print axioms Hilbert16.CleanRoom.PositiveAnalytic.child_raw_loss_on_fringe
