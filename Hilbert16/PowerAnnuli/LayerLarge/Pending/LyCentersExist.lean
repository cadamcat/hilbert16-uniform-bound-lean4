import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.Family
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.PowerAnnuli.LayerLarge.FieldDefs
import Hilbert16.PowerAnnuli.LayerLarge.RoomDefs
import Hilbert16.PowerAnnuli.LayerLarge.Rooms
import Hilbert16.PowerAnnuli.LayerLarge.Spec
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-!
# Library rooms over the realized centers: `exists_lyCenters`
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (sgnB)
open scoped Topology

variable {k r : ℕ}

private theorem lyCenterSet_isCompact {f : ComplexSpace (k + r + 1) → ℂ} {a b : Fin r → ℚ}
    {ω₀ : Space k} {K : LyConst} (W : LyRoom f a b ω₀ K) : IsCompact W.centerSet := by
  have hOrd : Continuous (fun c : ℝ × Space (lyDim k r) =>
      Hilbert16.BoxKernels.argOrd c.2) := by
    apply continuous_pi
    intro i
    change Continuous (fun c : ℝ × Space (lyDim k r) =>
      c.2 (Fin.castAdd 1 (Fin.castAdd (r + 1) i)))
    exact (continuous_apply _).comp continuous_snd
  have hProf : Continuous (fun c : ℝ × Space (lyDim k r) =>
      Hilbert16.BoxKernels.argProf c.2) := by
    apply continuous_pi
    intro j
    change Continuous (fun c : ℝ × Space (lyDim k r) =>
      c.2 (Fin.castAdd 1 (Fin.natAdd k j)))
    exact (continuous_apply _).comp continuous_snd
  have hlast : Continuous (fun c : ℝ × Space (lyDim k r) =>
      c.2 (Fin.last (k + (r + 1)))) :=
    (continuous_apply _).comp continuous_snd
  have hclosed : IsClosed W.centerSet := by
    have h1 : IsClosed {c : ℝ × Space (lyDim k r) | |c.1| ≤ K.Zc} :=
      isClosed_le continuous_fst.abs continuous_const
    have h2 : IsClosed {c : ℝ × Space (lyDim k r) |
        ‖Hilbert16.BoxKernels.argOrd c.2 - ω₀‖ ≤ K.ρO} :=
      isClosed_le ((hOrd.sub continuous_const).norm) continuous_const
    have h3 : IsClosed {c : ℝ × Space (lyDim k r) |
        ‖Hilbert16.BoxKernels.argProf c.2‖ ≤ K.Yc} :=
      isClosed_le hProf.norm continuous_const
    have h4 : IsClosed {c : ℝ × Space (lyDim k r) |
        c.2 (Fin.last (k + (r + 1))) ∈ Icc (0 : ℝ) 9} :=
      isClosed_Icc.preimage hlast
    have heq : W.centerSet = {c | |c.1| ≤ K.Zc} ∩
        ({c | ‖Hilbert16.BoxKernels.argOrd c.2 - ω₀‖ ≤ K.ρO} ∩
          ({c | ‖Hilbert16.BoxKernels.argProf c.2‖ ≤ K.Yc} ∩
            {c | c.2 (Fin.last (k + (r + 1))) ∈ Icc (0 : ℝ) 9})) := by
      ext c
      simp [LyRoom.centerSet]
    rw [heq]
    exact h1.inter (h2.inter (h3.inter h4))
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  let B : ℝ := max (‖ω₀‖ + K.ρO) (max K.Yc 9)
  let C : ℝ := max K.Zc B
  have hB : 0 ≤ B := by
    dsimp [B]
    exact le_trans (le_trans K.Yc_nonneg (le_max_left _ _)) (le_max_right _ _)
  have hC : 0 ≤ C := by
    dsimp [C]
    exact le_trans K.Zc_nonneg (le_max_left _ _)
  have hcoord {n : ℕ} (x : Space n) (i : Fin n) : |x i| ≤ ‖x‖ := by
    have hi := (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mp
      (le_rfl : ‖x‖ ≤ ‖x‖) i
    simpa [Real.norm_eq_abs] using hi
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨C, ?_⟩
  intro c hc
  rw [mem_closedBall, dist_zero_right, Prod.norm_def]
  refine max_le ?_ ?_
  · rw [Real.norm_eq_abs]
    exact hc.1.trans (le_max_left _ _)
  · have hOrdBound : ‖Hilbert16.BoxKernels.argOrd c.2‖ ≤ ‖ω₀‖ + K.ρO := by
      have heq : Hilbert16.BoxKernels.argOrd c.2 =
          (Hilbert16.BoxKernels.argOrd c.2 - ω₀) + ω₀ := by abel
      rw [heq]
      calc
        ‖(Hilbert16.BoxKernels.argOrd c.2 - ω₀) + ω₀‖ ≤
            ‖Hilbert16.BoxKernels.argOrd c.2 - ω₀‖ + ‖ω₀‖ := norm_add_le _ _
        _ = ‖ω₀‖ + ‖Hilbert16.BoxKernels.argOrd c.2 - ω₀‖ := add_comm _ _
        _ ≤ ‖ω₀‖ + K.ρO := by linarith [hc.2.1]
    have hvec : ‖c.2‖ ≤ B := by
      refine (pi_norm_le_iff_of_nonneg hB).mpr fun j => ?_
      refine Fin.lastCases ?_ (fun j => ?_) j
      · have hinterval : c.2 (Fin.last (k + (r + 1))) ∈ Icc (0 : ℝ) 9 :=
          hc.2.2.2
        have habs : |c.2 (Fin.last (k + (r + 1)))| ≤ 9 := by
          apply abs_le.mpr
          exact ⟨by linarith [hinterval.1], hinterval.2⟩
        calc
          ‖c.2 (Fin.last (k + (r + 1)))‖ =
              |c.2 (Fin.last (k + (r + 1)))| := Real.norm_eq_abs _
          _ ≤ 9 := habs
          _ ≤ max K.Yc 9 := le_max_right _ _
          _ ≤ B := le_max_right _ _
      · refine Fin.addCases (fun i => ?_) (fun j => ?_) j
        · calc
            ‖c.2 (Fin.castSucc (Fin.castAdd (r + 1) i))‖ =
                |Hilbert16.BoxKernels.argOrd c.2 i| := by
                  rw [Real.norm_eq_abs]
                  change |c.2 (Fin.castSucc (Fin.castAdd (r + 1) i))| =
                    |c.2 (Fin.castAdd 1 (Fin.castAdd (r + 1) i))|
                  exact congrArg (fun j : Fin (lyDim k r) => |c.2 j|) (Fin.ext rfl)
            _ ≤ ‖Hilbert16.BoxKernels.argOrd c.2‖ := @hcoord k _ i
            _ ≤ ‖ω₀‖ + K.ρO := hOrdBound
            _ ≤ B := le_max_left _ _
        · calc
            ‖c.2 (Fin.castSucc (Fin.natAdd k j))‖ =
                |Hilbert16.BoxKernels.argProf c.2 j| := by
                  rw [Real.norm_eq_abs]
                  change |c.2 (Fin.castSucc (Fin.natAdd k j))| =
                    |c.2 (Fin.castAdd 1 (Fin.natAdd k j))|
                  exact congrArg (fun i : Fin (lyDim k r) => |c.2 i|) (Fin.ext rfl)
            _ ≤ ‖Hilbert16.BoxKernels.argProf c.2‖ := @hcoord (r + 1) _ j
            _ ≤ K.Yc := hc.2.2.1
            _ ≤ max K.Yc 9 := le_max_left _ _
            _ ≤ B := le_max_right _ _
    exact hvec.trans (le_max_right _ _)

/- Proof sketch. Mirror `exists_longFamily` (Long/LongFamily.lean). For every
`c ∈ W.centerSet` and `κ σ : Bool` choose by `ly_room_lib` (with `W.spec_base_zero`) a room
`M c hc κ σ`, its threshold positivity and a library. The sets
`U c hc = {c' | ∀ κ σ, |c'.1 - c.1| < inRad ∧ ‖c'.2 - c.2‖ < pSlack}` are open neighbourhoods
of `c` (finite intersection of open sets, `iInter_mem` over `Bool × Bool`); compactness
of `W.centerSet` and `IsCompact.elim_nhds_subcover'` give a finite subcover `t`; index it by
`t.equivFin`. -/
/-- Finitely many library rooms cover the realized centers of a residual
layer room. Source: 10-terminal.tex:519-530. -/
theorem exists_lyCenters {f : ComplexSpace (k + r + 1) → ℂ} {a b : Fin r → ℚ} {ω₀ : Space k}
    {K : LyConst} (W : LyRoom f a b ω₀ K) (D : ℕ) : Nonempty (LyCenters W D) := by
  classical
  have hroom := fun (c : ℝ × Space (lyDim k r)) (hc : c ∈ W.centerSet)
      (κ σ : Bool) =>
    ly_room_lib (W.spec (sgnB κ * sgnB σ) σ D c hc) (W.spec_base_zero _ _ _ _ hc)
  choose R hthr hD hlib using hroom
  set U : ∀ c ∈ W.centerSet, Set (ℝ × Space (lyDim k r)) := fun c hc =>
    {c' | ∀ κ σ, |c'.1 - c.1| < (R c hc κ σ).inRad ∧
      ‖c'.2 - c.2‖ < (R c hc κ σ).pSlack} with hU
  have hUn : ∀ c (hc : c ∈ W.centerSet), U c hc ∈ 𝓝 c := by
    intro c hc
    have h1 : ∀ κ σ,
        {c' : ℝ × Space (lyDim k r) | |c'.1 - c.1| < (R c hc κ σ).inRad ∧
          ‖c'.2 - c.2‖ < (R c hc κ σ).pSlack} ∈ 𝓝 c := by
      intro κ σ
      refine IsOpen.mem_nhds ?_ ⟨by simpa using (R c hc κ σ).inRad_pos,
        by simpa using (R c hc κ σ).pSlack_pos⟩
      exact (isOpen_lt ((continuous_fst.sub continuous_const).abs) continuous_const).inter
        (isOpen_lt ((continuous_snd.sub continuous_const).norm) continuous_const)
    have : U c hc = ⋂ κ, ⋂ σ,
        {c' : ℝ × Space (lyDim k r) | |c'.1 - c.1| < (R c hc κ σ).inRad ∧
          ‖c'.2 - c.2‖ < (R c hc κ σ).pSlack} := by
      ext c'; simp [hU]
    rw [this]
    exact Filter.iInter_mem.mpr fun κ => Filter.iInter_mem.mpr (h1 κ)
  obtain ⟨t, ht⟩ := (lyCenterSet_isCompact W).elim_nhds_subcover' U hUn
  set e := t.equivFin
  refine ⟨{
    count := t.card
    c := fun m => (e.symm m).1.1
    hc := fun m => (e.symm m).1.2
    R := fun m κ σ => R _ (e.symm m).1.2 κ σ
    thr_pos := fun m κ σ => hthr _ (e.symm m).1.2 κ σ
    lib := fun m κ σ => Classical.choice (hlib _ (e.symm m).1.2 κ σ)
    cover := fun c hc => ?_ }⟩
  obtain ⟨x, hxt, hcx⟩ := mem_iUnion₂.mp (ht hc)
  refine ⟨e ⟨x, hxt⟩, fun κ σ => ?_⟩
  generalize hy : e.symm (e ⟨x, hxt⟩) = y
  rw [Equiv.symm_apply_apply] at hy
  subst hy
  exact hcx κ σ

end Hilbert16.PowerAnnuli
