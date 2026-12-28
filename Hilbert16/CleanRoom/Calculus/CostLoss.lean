import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.OwnPathEstimates
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.ScaleDisplacement
import Hilbert16.CleanRoom.Calculus.ScaleLoss
import Hilbert16.OneRateLayers.Pending.EnteringExceptionalLog
import Hilbert16.OneRateLayers.Pending.EnteringGuardBand
import Hilbert16.RequestRooms.AngularRooms
/-! # The cutoffs which a band admits

A band admits a cutoff at an earlier dependent node whose children are retained by the band, with an optional cosine of a
retained node. The size of the defects of a band is the sum of the exponentials of the negative costs of these finitely many
cutoffs. Far out, each of these costs dominates the scales of all rooms at the point, and the exceptional constants of all
bands which are entered there.
Source: `03-separation.tex:149–158,174–205`; `04-calculus.tex:110–127,407–489`; `02-flags.tex:793–805`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.ScaleLoss

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- A cutoff which a band admits: its node and the node of its cosine. Source: `03-separation.tex:174–205`. -/
structure Admissible (F : FlagSignature m k) (j r : Fin m) (node : Option (Fin m)) : Prop where
  earlier : r < j
  dependent : r ∉ range F.freeNode
  children : ∀ l, l < j → F.coefficient r l = 0
  cosine : ∀ l, node = some l → j ≤ l

open Classical in
/-- The cutoffs which a band admits. -/
def admissible (F : FlagSignature m k) (j : Fin m) : Finset (Fin m × Option (Fin m)) :=
  Finset.univ.filter fun x => Admissible F j x.1 x.2

theorem mem_admissible {j : Fin m} {x : Fin m × Option (Fin m)} : x ∈ admissible F j ↔ Admissible F j x.1 x.2 := by
  classical
  simp [admissible]

/-- The size of the defects of a band at one precision. Source: `04-calculus.tex:110–127`. -/
def defectSize {P : FreePath F} (D : BandDetermination P) (j : Fin m) (p : ℝ) (z : ℂ) : ℝ :=
  ∑ x ∈ admissible F j, Real.exp (-p * cutoffCost D x.1 x.2 z)

theorem defectSize_nonneg {P : FreePath F} (D : BandDetermination P) (j : Fin m) (p : ℝ) (z : ℂ) : 0 ≤ defectSize D j p z :=
  Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le

theorem defectSize_first {P : FreePath F} (D : BandDetermination P) {j : Fin m} (first : j.val = 0) (p : ℝ) (z : ℂ) :
    defectSize D j p z = 0 :=
  Finset.sum_eq_zero fun x hx => absurd (Fin.lt_def.mp (mem_admissible.mp hx).earlier) (by omega)

theorem le_defectSize {P : FreePath F} (D : BandDetermination P) {j r : Fin m} {node : Option (Fin m)}
    (h : Admissible F j r node) (p : ℝ) (z : ℂ) : Real.exp (-p * cutoffCost D r node z) ≤ defectSize D j p z :=
  Finset.single_le_sum (f := fun x : Fin m × Option (Fin m) => Real.exp (-p * cutoffCost D x.1 x.2 z))
    (fun _ _ => (Real.exp_pos _).le) (mem_admissible.mpr h : (r, node) ∈ _)

/-- Equal logarithms give equal costs. -/
theorem cutoffCost_congr {P P' : FreePath F} {D : BandDetermination P} {D' : BandDetermination P'} {z : ℂ}
    (same : ∀ l, D.logarithm l z = D'.logarithm l z) (r : Fin m) (node : Option (Fin m)) :
    cutoffCost D r node z = cutoffCost D' r node z := by
  unfold cutoffCost
  rw [same r]
  cases node with
  | none => rfl
  | some l => simp only [Option.elim, same l]

theorem defectSize_congr {P P' : FreePath F} {D : BandDetermination P} {D' : BandDetermination P'} {z : ℂ}
    (same : ∀ l, D.logarithm l z = D'.logarithm l z) (j : Fin m) (p : ℝ) : defectSize D j p z = defectSize D' j p z :=
  Finset.sum_congr rfl fun x _ => by rw [cutoffCost_congr same]

/-- Far out, the retained reference logarithms of a room are small against the costs of its cutoffs. -/
theorem exists_reference_loss (A : ControlledPacketTests F b R ι) (rooms : A.InAngularRooms) (order : m + 3 ≤ R.taylorOrder)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ L, ∀ i sign (j r : Fin m) node z, Admissible F j r node → z ∈ ((A.test i).geometry.room sign j).domain →
      Far (A.test i).path L z.re → ∀ l, j ≤ l →
        (A.test i).path.referenceLog l z.re ≤ δ * cutoffCost ((A.test i).geometry.determination sign j) r node z + 2 := by
  obtain ⟨L₁, h₁⟩ := exists_scale_loss A rooms order hδ
  obtain ⟨L₂, h₂⟩ := exists_error A (ε := 1) one_pos
  refine ⟨max L₁ L₂, fun i sign j r node z h hz far l hl => ?_⟩
  have loss := h₁ r h.dependent i sign j z h.earlier h.children hz (far.mono (le_max_left _ _)) node h.cosine sign j l hl hz
  have error := h₂ i sign j z hz (far.mono (le_max_right _ _))
  have angle := (abs_le.mp ((A.test i).geometry.angular_real sign j l z hl hz)).1
  have size : (((A.test i).geometry.determination sign j).logarithm l z).re ≤
      logPlusNorm (((A.test i).geometry.determination sign j).scale l z) := by
    rw [logPlusNorm, BandDetermination.scale, Complex.norm_exp]
    exact (Real.log_exp _).symm.le.trans (Real.log_le_log (Real.exp_pos _) (le_max_right _ _))
  linarith [abs_nonneg (((A.test i).geometry.determination sign j).scale l z).re]

/-- Far out, the exceptional constant of every band which is entered at a point is small against the costs of the cutoffs there,
up to a constant. Source: `02-flags.tex:793–805`; `03-separation.tex:149–158,174–204`. -/
theorem exists_exceptional_loss (A : ControlledPacketTests F b R ι) (rooms : A.InAngularRooms) (order : m + 3 ≤ R.taylorOrder)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ L K, 0 ≤ K ∧ ∀ i sign (j r : Fin m) node z, Admissible F j r node → z ∈ ((A.test i).geometry.room sign j).domain →
      Far (A.test i).path L z.re → ∀ sign' j', z ∈ ((A.test i).geometry.room sign' j').belowSide →
        z ∉ ((A.test i).geometry.room sign' j').fringe →
          (A.test i).path.enteringExceptional j' ≤ δ * cutoffCost ((A.test i).geometry.determination sign j) r node z + K := by
  obtain ⟨C, C0, entering⟩ := controlled_enteringExceptional_le_log A
  let η := δ / (C + 1)
  have hη : 0 < η := div_pos hδ (by linarith)
  have small : C * η ≤ δ := by
    dsimp only [η]
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  obtain ⟨L, reference⟩ := exists_reference_loss A rooms order hη
  let S : ℝ := ∑ r : Fin m, ∑ l : Fin m, |F.coefficient r l|
  have S0 : 0 ≤ S := Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  have rows (r : Fin m) : ∑ l, |F.coefficient r l| ≤ S :=
    Finset.single_le_sum (f := fun r : Fin m => ∑ l, |F.coefficient r l|)
      (fun r _ => Finset.sum_nonneg fun l _ => abs_nonneg _) (Finset.mem_univ r)
  let Q : ℝ := S + bound A
  have Q1 : 1 ≤ Q := by
    have := one_le_bound A
    dsimp only [Q]
    linarith
  have logQ : 0 ≤ Real.log Q := Real.log_nonneg Q1
  refine ⟨max L 1, C + C * (Real.log Q + 2), by positivity, fun i sign j r node z h hz far sign' j' below out => ?_⟩
  let T := A.test i
  let cost := cutoffCost (T.geometry.determination sign j) r node z
  have cost0 : 0 ≤ cost := cutoffCost_nonneg T.geometry hz r h.cosine
  have start : T.geometry.commonStart < z.re := after_start hz
  have hj0 : 0 < j.val := by have := Fin.lt_def.mp h.earlier; omega
  have refs := reference i sign j r node z h hz (far.mono (le_max_left _ _))
  have one : Far T.path 1 z.re := far.mono (le_max_right _ _)
  have total {x : ℝ} (hx : x ≤ η * cost + (Real.log Q + 2)) : C + C * x ≤ δ * cost + (C + C * (Real.log Q + 2)) := by
    have := mul_le_mul_of_nonneg_left hx C0
    nlinarith [mul_le_mul_of_nonneg_right small cost0]
  rcases enteringGuard_band T.geometry hj0 hz below out with zero | le
  · have none : T.path.enteringExceptional j' = 0 := by simp [FreePath.enteringExceptional, zero]
    change T.path.enteringExceptional j' ≤ _
    rw [none]
    positivity
  have pos : 0 < j'.val := hj0.trans_le (Fin.le_def.mp le)
  refine (entering i j' pos z.re start).trans (total ?_)
  have bounded (l : Fin m) (hl : 0 < T.path.referenceLog l z.re) (small : T.path.referenceLog l z.re ≤ η * cost + 2) :
      Real.log (T.path.referenceLog l z.re) ≤ η * cost + (Real.log Q + 2) := by
    have := Real.log_le_sub_one_of_pos hl
    linarith
  rcases le.eq_or_lt with eq | lt
  swap
  · have := Fin.lt_def.mp lt
    exact bounded _ (zero_lt_one.trans_le (one.log _)) (refs _ (Fin.le_def.mpr (by simp only; omega)))
  subst eq
  -- the preceding node lies at or after the node of the cutoff
  have rj := Fin.lt_def.mp h.earlier
  have before : T.path.referenceLog ⟨j.val - 1, by omega⟩ z.re ≤ T.path.referenceLog r z.re := by
    rcases (show r ≤ ⟨j.val - 1, by omega⟩ from Fin.le_def.mpr (by simp only; omega)).eq_or_lt with eq | lt
    · rw [eq]
    · linarith [one.gap _ _ lt]
  refine (Real.log_le_log (zero_lt_one.trans_le (one.log _)) before).trans ?_
  have cut : T.workingAnchor - R.backstep < z.re := T.cut_lt_re_of_mem_room hz
  have background : T.path.referenceBackground z.re r ≤ bound A := by
    have := reference_jet_le A i cut r (a := 0) (Nat.zero_le _)
    simp only [realJet, Function.iterate_zero, id_eq, Complex.norm_real, Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (le_max_right _ _))
  let X := η * cost + 2
  have X0 : 0 ≤ X := by positivity
  have size : T.path.referenceLog r z.re ≤ Q * Real.exp X := by
    rw [T.path.dependent_agreement r z.re (T.geometry.path_start.trans_lt start) h.dependent]
    have terms : ∑ l, F.coefficient r l * Real.exp (T.path.referenceLog l z.re) ≤ S * Real.exp X := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (rows r) (Real.exp_pos X).le)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun l _ => ?_
      by_cases hl : j ≤ l
      · exact mul_le_mul (le_abs_self _) (Real.exp_le_exp.mpr (refs l hl)) (Real.exp_pos _).le (abs_nonneg _)
      · rw [h.children l (not_le.mp hl)]
        simp
    have := mul_le_mul_of_nonneg_left (Real.one_le_exp X0) (bound_pos A).le
    dsimp only [Q]
    linarith
  calc Real.log (T.path.referenceLog r z.re) ≤ Real.log (Q * Real.exp X) :=
        Real.log_le_log (zero_lt_one.trans_le (one.log _)) size
    _ = Real.log Q + X := by rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
    _ = _ := by dsimp only [X]; ring

#print axioms exists_reference_loss
#print axioms exists_exceptional_loss

end Hilbert16.CleanRoom.ScaleLoss
