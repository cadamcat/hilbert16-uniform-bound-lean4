import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PiecewiseTaylor.PiecewiseTaylorBounds
import Hilbert16.Blueprint.FlagCalculus.PiecewiseTaylor.PiecewiseTaylorData
import Hilbert16.Blueprint.FlagCalculus.PiecewiseTaylor.ResidualCurveJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.ColumnResidual
import Hilbert16.CleanRoom.Calculus.GraphVerticalJetEstimate
import Hilbert16.CleanRoom.Calculus.HistoryResidual
import Hilbert16.CleanRoom.Calculus.VerticalAnalyticTaylor
import Hilbert16.CleanRoom.Calculus.VerticalResidualCuts
import Hilbert16.DifferentialClearing.TaylorResidual
/-! # Taylor's theorem along the bands of a column

Functions of the height are given band by band on one column. They are flat at the real axis to one order, have
bounded derivatives of this order on their bands, and differ on the good collars by less than the corresponding
powers of the height. Then every derivative has the size of the remaining power of the height.
Source: `02-flags.tex:581–634`; `03-separation.tex:115–147`; `04-calculus.tex:664–669,835–889,971–996`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.FlagContours
open scoped Topology

variable {m k q : ℕ} {F : FlagSignature m k}

theorem contDiffAt_residualCurveJet {f : ℝ → ComplexSpace q} {v : ℝ} {N : ℕ} (smooth : ContDiffAt ℝ N f v) {a : ℕ}
    (low : a ≤ N) : ContDiffAt ℝ (N - a : ℕ) (residualCurveJet a f) v := by
  induction a with
  | zero => exact smooth
  | succ a ih =>
    have h := ih (by omega)
    have same : residualCurveJet (a + 1) f = fun x => (fderiv ℝ (residualCurveJet a f) x) 1 := by
      funext x
      simp only [residualCurveJet, Function.iterate_succ_apply']
      exact (fderiv_apply_one_eq_deriv (f := (fun g : ℝ → ComplexSpace q => deriv g)^[a] f) (x := x)).symm
    rw [same]
    exact (h.fderiv_right (m := (N - (a + 1) : ℕ)) (by
      have : N - (a + 1) + 1 = N - a := by omega
      exact_mod_cast this.le)).clm_apply contDiffAt_const

theorem residualCurveJet_iterate (f : ℝ → ComplexSpace q) (a a' : ℕ) :
    residualCurveJet a' (residualCurveJet a f) = residualCurveJet (a' + a) f :=
  (Function.iterate_add_apply (fun g : ℝ → ComplexSpace q => deriv g) a' a f).symm

/-- Taylor's theorem through the bands below one point of a column.
Source: `02-flags.tex:581–634`; `04-calculus.tex:835–889,971–996`. -/
theorem columnPieces_le {Q : FreePath F} (G : AngularGeometry Q) {sign : Bool} {t : ℝ} {N : ℕ} (N0 : 0 < N)
    (value : Fin m → ℝ → ComplexSpace q) {H D : ℝ} (H0 : 0 ≤ H) (D0 : 0 ≤ D) {first : Fin m} (first0 : first.val = 0)
    (start : ContDiffAt ℝ N (value first) 0) (zero : ∀ a < N, residualCurveJet a (value first) 0 = 0)
    (interior : ∀ v, 0 < v → ∀ j, atHeight sign t v ∈ (G.room sign j).belowSide →
      ContDiffAt ℝ N (value j) v ∧ ‖residualCurveJet N (value j) v‖ ≤ H)
    (seam : ∀ v, 0 < v → ∀ j j' : Fin m, j'.val = j.val + 1 → atHeight sign t v ∈ (G.room sign j).collar →
      atHeight sign t v ∈ (G.room sign j).belowSide → ∀ a < N,
        ‖residualCurveJet a (value j') v - residualCurveJet a (value j) v‖ ≤ D * v ^ (N - a))
    {band : Fin m} {v : ℝ} (v0 : 0 < v) (target : atHeight sign t v ∈ (G.room sign band).belowSide) :
    ‖value band v‖ ≤ (H + (m * N : ℕ) * D) * v ^ N := by
  obtain ⟨cut, cut0, ordered, joins, covered, sample⟩ := exists_verticalResidualCuts G sign band v0 target
  let piece (a : Fin (band.val + 1)) := value (residualBand band a)
  have positive (a : ℕ) (low : a ≤ band.val) : 0 < cut (a + 1) := by
    induction a with
    | zero => rw [← cut0]; exact ordered 0 low
    | succ a ih => exact (ih (by omega)).trans (ordered (a + 1) low)
  have nonneg (a : Fin (band.val + 1)) : 0 ≤ cut a.val := by
    rcases Nat.eq_zero_or_pos a.val with h | h
    · rw [h, cut0]
    · have := positive (a.val - 1) (by have := a.isLt; omega)
      rw [Nat.sub_add_cancel h] at this
      exact this.le
  have firstBand (a : Fin (band.val + 1)) (h : a.val = 0) : residualBand band a = first := Fin.ext (h.trans first0.symm)
  have inner (a : Fin (band.val + 1)) (s : ℝ) (s0 : 0 < s) (hs : s ∈ Icc (cut a.val) (cut (a.val + 1))) :=
    interior s s0 _ (covered a s hs)
  have origin (a : Fin (band.val + 1)) (hs : (0 : ℝ) ∈ Icc (cut a.val) (cut (a.val + 1))) : a.val = 0 := by
    by_contra h
    have := positive (a.val - 1) (by have := a.isLt; omega)
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h)] at this
    exact absurd hs.1 (not_le.mpr this)
  have pieces (a : Fin (band.val + 1)) (s : ℝ) (hs : s ∈ Icc (cut a.val) (cut (a.val + 1))) :
      ContDiffAt ℝ N (piece a) s := by
    rcases ((nonneg a).trans hs.1).eq_or_lt with h | h
    · subst h
      dsimp only [piece]
      rw [firstBand a (origin a hs)]
      exact start
    · exact (inner a s h hs).1
  let room (a : Fin (band.val + 1)) := ⋃ W : {W : Set ℝ // IsOpen W ∧ ContDiffOn ℝ N (piece a) W}, W.val
  have around (a : Fin (band.val + 1)) (s : ℝ) (hs : s ∈ Icc (cut a.val) (cut (a.val + 1))) :
      ∃ W : Set ℝ, IsOpen W ∧ s ∈ W ∧ ContDiffOn ℝ N (piece a) W := by
    obtain ⟨W, near, jets⟩ := (pieces a s hs).contDiffOn (m := N) le_rfl (by simp)
    obtain ⟨V, sub, openV, sV⟩ := _root_.mem_nhds_iff.mp near
    exact ⟨V, openV, sV, jets.mono sub⟩
  have highest (a : Fin (band.val + 1)) (s : ℝ) (hs : s ∈ Icc (cut a.val) (cut (a.val + 1))) :
      ‖residualCurveJet N (piece a) s‖ ≤ H := by
    rcases ((nonneg a).trans hs.1).eq_or_lt with h | h
    · subst h
      obtain ⟨W, openW, hit, jets⟩ := around a 0 hs
      have continuous : ContinuousAt (residualCurveJet N (piece a)) 0 := by
        have h := (jets.continuousOn_iteratedDerivWithin le_rfl openW.uniqueDiffOn).continuousAt (openW.mem_nhds hit)
        refine h.congr ?_
        filter_upwards [openW.mem_nhds hit] with x hx
        rw [iteratedDerivWithin_of_isOpen openW hx, residualCurveJet, iteratedDeriv_eq_iterate]
      have near : ∀ᶠ x in 𝓝[>] (0 : ℝ), ‖residualCurveJet N (piece a) x‖ ≤ H := by
        have top : 0 < cut (a.val + 1) := positive a.val (Nat.lt_succ_iff.mp a.isLt)
        filter_upwards [Ioo_mem_nhdsGT top] with x hx
        have bottom : cut a.val = 0 := by rw [origin a hs, cut0]
        exact (inner a x hx.1 ⟨bottom.le.trans hx.1.le, hx.2.le⟩).2
      exact le_of_tendsto ((continuous.norm).tendsto.mono_left nhdsWithin_le_nhds) near
    · exact (inner a s h hs).2
  let data : PiecewiseTaylorData q band.val N := {
    order_positive := N0
    cut := cut
    starts_zero := cut0
    ordered := ordered
    residual := piece
    room := room
    room_open := fun a => isOpen_iUnion fun W => W.property.1
    interval_room := fun a s hs => by
      obtain ⟨W, openW, hit, jets⟩ := around a s hs
      exact mem_iUnion.mpr ⟨⟨W, openW, jets⟩, hit⟩
    smooth := fun a s hs => by
      obtain ⟨W, hW⟩ := mem_iUnion.mp hs
      exact (W.property.2.contDiffAt (W.property.1.mem_nhds hW)).contDiffWithinAt
    initial_zero := fun a ha => by
      change residualCurveJet a (value (residualBand band 0)) 0 = 0
      rw [firstBand 0 rfl]
      exact zero a ha
    constant := H
    constant_nonnegative := H0
    highest_bound := highest }
  have bound := (Packages.piecewise_taylor_residual_proof data).power_bound D D0 (fun s a ha => by
    let x := cut (s.val + 1)
    have x0 : 0 < x := positive s.val s.isLt.le
    have below := covered s.castSucc x ⟨(ordered s.val s.isLt.le).le, le_rfl⟩
    exact seam x x0 (residualBand band s.castSucc) (residualBand band s.succ) rfl (joins s) below a ha)
    (Fin.last band.val) v sample
  refine bound.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg v0.le _))
  have divided : H / (N.factorial : ℝ) ≤ H := div_le_self H0 (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N))
  have count : ((band.val * N : ℕ) : ℝ) ≤ ((m * N : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_right N band.isLt.le
  exact add_le_add divided (mul_le_mul_of_nonneg_right count D0)

/-- All derivatives of the pieces, below the order of flatness.
Source: `04-calculus.tex:664–669,971–996`. -/
theorem columnPieces_jet_le {Q : FreePath F} (G : AngularGeometry Q) {sign : Bool} {t : ℝ} {N : ℕ}
    (value : Fin m → ℝ → ComplexSpace q) {H D : ℝ} (H0 : 0 ≤ H) (D0 : 0 ≤ D) {first : Fin m} (first0 : first.val = 0)
    (start : ContDiffAt ℝ N (value first) 0) (zero : ∀ a < N, residualCurveJet a (value first) 0 = 0)
    (interior : ∀ v, 0 < v → ∀ j, atHeight sign t v ∈ (G.room sign j).belowSide →
      ContDiffAt ℝ N (value j) v ∧ ‖residualCurveJet N (value j) v‖ ≤ H)
    (seam : ∀ v, 0 < v → ∀ j j' : Fin m, j'.val = j.val + 1 → atHeight sign t v ∈ (G.room sign j).collar →
      atHeight sign t v ∈ (G.room sign j).belowSide → ∀ a < N,
        ‖residualCurveJet a (value j') v - residualCurveJet a (value j) v‖ ≤ D * v ^ (N - a))
    {band : Fin m} {v : ℝ} (v0 : 0 < v) (target : atHeight sign t v ∈ (G.room sign band).belowSide) {a : ℕ} (low : a < N) :
    ‖residualCurveJet a (value band) v‖ ≤ (H + (m * N : ℕ) * D) * v ^ (N - a) := by
  have h := columnPieces_le G (N := N - a) (by omega) (fun j => residualCurveJet a (value j)) H0 D0 first0
    (contDiffAt_residualCurveJet start low.le) (fun a' ha => by
      rw [residualCurveJet_iterate]
      exact zero _ (by omega))
    (fun v v0 j hj => by
      obtain ⟨smooth, bound⟩ := interior v v0 j hj
      refine ⟨contDiffAt_residualCurveJet smooth low.le, ?_⟩
      rw [residualCurveJet_iterate, Nat.sub_add_cancel low.le]
      exact bound)
    (fun v v0 j j' next collar below a' ha => by
      rw [residualCurveJet_iterate, residualCurveJet_iterate]
      have h := seam v v0 j j' next collar below (a' + a) (by omega)
      rwa [show N - (a' + a) = N - a - a' by omega] at h) v0 target
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg v0.le _))
  have count : ((m * (N - a) : ℕ) : ℝ) ≤ ((m * N : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_left m (Nat.sub_le N a)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right count D0)

#print axioms columnPieces_jet_le

end Hilbert16.CleanRoom
