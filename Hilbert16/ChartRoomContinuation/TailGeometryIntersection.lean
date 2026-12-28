import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ChartRoomContinuation.TailRoomIntersection
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.CutInside
import Hilbert16.TerminalAtlas.Pending.InitialChartData.RetainedConstants
/-! # Retaining the angular geometry of an interpolated test on a far tail -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Hilbert16.Blueprint
open private cutReplaceRooms from Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.CutInside
open private interpolate interpolate_before interpolate_le le_interpolate interpolate_lt from
  Hilbert16.ChartRoomContinuation.TailRoomIntersection

/-- Two geometries with the same retained contours and real rates on the
far tail admit one geometry on the first path. The whole region up to the
chosen column is retained. Past that column all three kinds of owner
region lie in the corresponding regions of the second geometry.
Source: `03-separation.tex:106–147`, `04-calculus.tex:46–77,95–109`. -/
theorem AngularGeometry.exists_tailIntersection {m k : ℕ} {F : FlagSignature m k}
    {P Q : FreePath F} (G : AngularGeometry P) (H : AngularGeometry Q) (U M : ℝ)
    (start : H.commonStart ≤ U) (sameReference : P.referenceLog = Q.referenceLog)
    (epsilon : G.epsilon = H.epsilon) (hG : G.constant ≤ M) (hH : H.constant ≤ M)
    (good : ∀ sign j u, U < u → (H.room sign j).good u = (G.room sign j).good u)
    (side : ∀ sign j u, U < u → (H.room sign j).side u = (G.room sign j).side u) :
    ∃ G' : AngularGeometry P,
      G'.commonStart = G.commonStart ∧ G'.determination = G.determination ∧
      G'.sideWeight = G.sideWeight ∧ G'.sidePower = G.sidePower ∧ G'.epsilon = G.epsilon ∧
      G'.constant = M ∧ G'.error = G.error ∧ G'.jetOrder = G.jetOrder ∧
      G'.polylogPower = G.polylogPower ∧ G'.bufferPower = G.bufferPower ∧
      (∀ sign j, (G'.room sign j).good = (G.room sign j).good ∧
        (G'.room sign j).side = (G.room sign j).side ∧
        (G'.room sign j).upper = (G.room sign j).upper ∧
        (G'.room sign j).sideWidth = (G.room sign j).sideWidth ∧
        (∀ u, (G.room sign j).lower u ≤ (G'.room sign j).lower u) ∧
        (G'.room sign j).domain ⊆ (G.room sign j).domain ∧
        (G'.room sign j).collar ⊆ (G.room sign j).collar ∧
        (G'.room sign j).fringe ⊆ (G.room sign j).fringe) ∧
      (∀ sign j z, z.re ≤ U → z ∈ (G.room sign j).domain → z ∈ (G'.room sign j).domain) ∧
      ∀ sign j z, U + 1 ≤ z.re →
        (z ∈ (G'.room sign j).belowSide → z ∈ (H.room sign j).belowSide) ∧
        (z ∈ (G'.room sign j).collar → z ∈ (H.room sign j).collar) ∧
        (z ∈ (G'.room sign j).fringe → z ∈ (H.room sign j).fringe) := by
  let G₁ := Hilbert16.TerminalAtlas.InitialChartData.Retained.enlargeConstant G M hG
  let H₁ := Hilbert16.TerminalAtlas.InitialChartData.Retained.enlargeConstant H M hH
  let rooms (sign : Bool) (j : Fin m) :=
    (G.room sign j).tailIntersection (H.room sign j) U ((le_of_eq (H.common_start sign j)).trans start) (good sign j)
  have lower_le (sign : Bool) (j : Fin m) (u : ℝ) :
      (G.room sign j).lower u ≤ (rooms sign j).lower u :=
    le_interpolate le_rfl (le_max_left _ _)
  have collar_le (sign : Bool) (j : Fin m) (u : ℝ) :
      (rooms sign j).collarWidth u ≤ (G.room sign j).collarWidth u :=
    interpolate_le le_rfl (min_le_left _ _)
  have sub (sign : Bool) (j : Fin m) : (rooms sign j).domain ⊆ (G.room sign j).domain := by
    intro z hz
    exact ⟨hz.1, (lower_le sign j z.re).trans_lt hz.2.1, hz.2.2⟩
  have collarSub (sign : Bool) (j : Fin m) : (rooms sign j).collar ⊆ (G.room sign j).collar :=
    fun z hz => ⟨sub sign j hz.1, hz.2.trans_le (collar_le sign j z.re)⟩
  have fringeSub (sign : Bool) (j : Fin m) : (rooms sign j).fringe ⊆ (G.room sign j).fringe :=
    fun z hz => ⟨sub sign j hz.1, (sub_le_sub_left (collar_le sign j z.re) _).trans_lt hz.2.1, hz.2.2⟩
  have hStartG (sign : Bool) (j : Fin m) {u : ℝ} (hu : G.commonStart < u) : (G.room sign j).start < u :=
    (G.common_start sign j).symm ▸ hu
  have hStartH (sign : Bool) (j : Fin m) {u : ℝ} (hu : U < u) : (H.room sign j).start < u :=
    (H.common_start sign j).symm ▸ (start.trans_lt hu)
  have cw (sign : Bool) (j : Fin m) (u : ℝ) (hu : G.commonStart < u) :
      G.epsilon j / (M * (P.rate j u) ^ 2) ≤ (rooms sign j).collarWidth u := by
    have old : G.epsilon j / (M * (P.rate j u) ^ 2) ≤ (G.room sign j).collarWidth u :=
      G₁.collar_width_lower sign j u (hStartG sign j hu)
    by_cases h : u ≤ U
    · simpa only [rooms, BandRoom.tailIntersection, interpolate_before h] using old
    · have new : G.epsilon j / (M * (P.rate j u) ^ 2) ≤ (H.room sign j).collarWidth u := by
        rw [epsilon, FreePath.rate, sameReference]
        exact H₁.collar_width_lower sign j u (hStartH sign j (lt_of_not_ge h))
      exact le_interpolate old (le_min old new)
  have entering (sign : Bool) (j : Fin m) (hj : 0 < j.val) (u : ℝ) (hu : G.commonStart < u) :
      (rooms sign j).lower u =
        (rooms sign ⟨j.val - 1, by omega⟩).good u - (rooms sign ⟨j.val - 1, by omega⟩).collarWidth u := by
    let p : Fin m := ⟨j.val - 1, by omega⟩
    change interpolate U u ((G.room sign j).lower u)
        (max ((G.room sign j).lower u) ((H.room sign j).lower u)) =
      (G.room sign p).good u -
        interpolate U u ((G.room sign p).collarWidth u)
          (min ((G.room sign p).collarWidth u) ((H.room sign p).collarWidth u))
    by_cases h : u ≤ U
    · rw [interpolate_before h, interpolate_before h]
      exact G.entering_boundary sign j hj u hu
    · have late := lt_of_not_ge h
      rw [G.entering_boundary sign j hj u hu, H.entering_boundary sign j hj u (start.trans_lt late),
        good sign p u late]
      have maxEqual (g w₁ w₂ : ℝ) : max (g - w₁) (g - w₂) = g - min w₁ w₂ := by
        rcases le_total w₁ w₂ with h₁ | h₂
        · rw [min_eq_left h₁, max_eq_left (sub_le_sub_left h₁ _)]
        · rw [min_eq_right h₂, max_eq_right (sub_le_sub_left h₂ _)]
      rw [maxEqual]
      unfold interpolate
      ring
  have overlapCollar (sign : Bool) (j : Fin m) (hj : 0 < j.val) :
      (rooms sign ⟨j.val - 1, by omega⟩).collar ⊆ (rooms sign j).domain := by
    intro z hz
    let p : Fin m := ⟨j.val - 1, by omega⟩
    have before : G.commonStart < z.re := (G.common_start sign p) ▸ hz.1.1
    have inherited := G.entering_overlap sign j hj (collarSub sign p hz)
    refine ⟨inherited.1, ?_, inherited.2.2⟩
    rw [entering sign j hj z.re before]
    linarith [(abs_lt.mp hz.2).1]
  have overlapFringe (sign : Bool) (j : Fin m) (hj : j.val + 1 < m) :
      (rooms sign j).fringe ⊆ (rooms sign ⟨j.val + 1, hj⟩).domain := by
    intro z hz
    let q : Fin m := ⟨j.val + 1, hj⟩
    have before : G.commonStart < z.re := (G.common_start sign j) ▸ hz.1.1
    have inherited := G.fringe_overlap sign j hj (fringeSub sign j hz)
    have pred : (⟨q.val - 1, by omega⟩ : Fin m) = j := Fin.ext (by simp [q])
    refine ⟨inherited.1, ?_, inherited.2.2⟩
    rw [entering sign q (Nat.zero_lt_succ _) z.re before, pred]
    exact hz.2.1
  have ray (j : Fin m) (hj : j.val = 0) (sign : Bool) (u : ℝ) (hu : G.commonStart < u) :
      (u : ℂ) ∈ (rooms sign j).domain := by
    have old := G.root_ray j hj sign u (hStartG sign j hu)
    refine ⟨old.1, ?_, old.2.2⟩
    have oldLow : (G.room sign j).lower u < 0 := by
      simpa only [Complex.ofReal_re, signedHeight, Complex.ofReal_im, mul_zero] using old.2.1
    change interpolate U u ((G.room sign j).lower u)
      (max ((G.room sign j).lower u) ((H.room sign j).lower u)) < signedHeight sign (u : ℂ)
    simp only [signedHeight, Complex.ofReal_im, mul_zero]
    by_cases early : u ≤ U
    · simpa only [interpolate_before early] using oldLow
    · have new := H.root_ray j hj sign u (hStartH sign j (lt_of_not_ge early))
      have newLow : (H.room sign j).lower u < 0 := by
        simpa only [Complex.ofReal_re, signedHeight, Complex.ofReal_im, mul_zero] using new.2.1
      exact interpolate_lt oldLow (max_lt oldLow newLow)
  obtain ⟨G', itsRooms, hstart, hdet, hweight, hpower, heps, hconst, herr, hjets, hlog, hbuffer⟩ :=
    cutReplaceRooms G₁ rooms G.bufferPower le_rfl G.common_start (fun _ _ => rfl) (fun _ _ => rfl)
      (fun sign j u _ => collar_le sign j u) cw
      (fun sign j u hu => (collar_le sign j u).trans (G₁.collar_width_upper sign j u (hStartG sign j hu)))
      (fun sign j u hu => (collar_le sign j u).trans (G₁.collar_width_quarter sign j u (hStartG sign j hu)))
      sub (fun _ _ _ _ => le_rfl)
      (fun sign j u hu => G₁.side_width_lower sign j u (hStartG sign j hu))
      entering overlapCollar overlapFringe ray
      (fun j hj sign u hu =>
        (neg_le_neg (lower_le sign j u)).trans (G.first_lower j hj sign u hu))
  refine ⟨G', hstart, hdet, hweight, hpower, heps, hconst, herr, hjets, hlog, hbuffer, ?_, ?_, ?_⟩
  · rw [itsRooms]
    exact fun sign j => ⟨rfl, rfl, rfl, rfl, lower_le sign j, sub sign j, collarSub sign j, fringeSub sign j⟩
  · rw [itsRooms]
    intro sign j z early hz
    exact BandRoom.tailIntersection_keeps_sample _ _ _ _ _ early hz
  · rw [itsRooms]
    intro sign j z late
    exact BandRoom.tailIntersection_regions _ _ _ _ _ (side sign j) late

#print axioms AngularGeometry.exists_tailIntersection

end Hilbert16.OneRateLayers.PathSupply
